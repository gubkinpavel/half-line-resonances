# План формализации

Составлен 25.12.2026. Источник: `resonances_half_line.tex`. Номера теорем и формул даны по
рукописи. Математические подробности каждого этапа: `blueprint/route.md`.

## 1. Объём: формулировки

| Рукопись | Теорема в `Challenge.lean` |
|---|---|
| определение функции Йоста, §1 | `jostFunction_spec` |
| собственные значения и нули `w`, §1, приложение A | `isEigenvalue_iff`, `noEigenvalues_iff` |
| теорема A (Коротяев): критерий | `jost_iff`, с собственными значениями `jost_iff_eigen` |
| теорема A: единственность, тип, `b` | `jost_injective`, `jost_type` |
| лемма 3.1 | `phase_derivative` |
| теорема 1.1 | `full_iff`, `full_unique` |
| замечание в §3.2: резонансов бесконечно много | `resonances_infinite` |
| следствие 3.2 | `full_of_simple` |
| теорема 1.2 | `incl_iff`, `incl_length` |
| раздел 5: задача (5.1) и второе доказательство | `interpolation`, `interpolation_inclusion` |
| теорема 1.3 | `strip_lower`, `strip_sharp` |
| (6.1) | `regular_solution` |
| лемма 6.1 | `realize` |
| предложение 6.2 и два примера после него | `single`, `example_power`, `example_log` |
| теорема A.1 | `eigen_iff`, `eigen_unique` |
| теорема A.2 | `incl_eigen_iff` |

Не входит то, что в рукописи только процитировано и в доказательствах не используется: асимптотика
`N_q(r)`, оценка (1.6), достаточные условия из [BG], теорема Саймона,
асимптотика примера из [BBP, замечание 5].

## 2. Перечень доказательств рукописи

Проект закончен, когда закрыты все строки. «Готово» ставится, когда рассуждение есть в `HalfLine/`,
даже если соответствующего утверждения нет в `Challenge.lean`.

| № | Место | Что доказывается | Этап | Состояние |
|---|---|---|---|---|
| 1 | §2, после теоремы A | `type F = 2ℓ(q)`, формула для `b` | 4 | готово: `ExpType`, `JostPW` |
| 2 | §2, (2.2) | признак Пэли — Винера | 2 | готово: `PaleyWienerCriterion` |
| 3 | §2, (2.3) | умножение на рациональную `R` сохраняет (2.1) | 2 | готово: `PaleyWienerRational` |
| 4 | §2 | нижняя оценка (1.7) | 5 | готово: `StripLower` |
| 5 | §3.1 | лемма 3.1 | 6 | готово: `JostInner`, `InnerFactor`, `Phase` |
| 6 | §3.2 | необходимость в теореме 1.1, `m = 0, 1`; бесконечность `Res(q)` | 6 | готово: `LogPhase`, `LogTail`, `RemoveZero`, `FullNecessity` |
| 7 | §3.3 | (3.5), произведение Бляшке, (3.6) | 7 | готово: `PoissonBlaschke`, `Blaschke` |
| 8 | §3.3 | (3.7), (3.8), построение `U` и `F`, склейка (3.9) | 7 | готово: `PhaseIntegral`, `HalfLineProjection`, `HalfLineLog`, `ReconstructLog`, `Reconstruct` |
| 9 | §3.3 | случай `m = 1`, единственность | 7 | готово: `ReconstructZero`, `FullMain` |
| 10 | §3.3 | следствие 3.2 | 7 | готово: `Simple` |
| 11 | §4, начало | необходимость в теореме 1.2 | 8 | готово: `InclNecessityScale`, `InclNecessity` |
| 12 | §4.1 | свойства `φ`, (4.2), `P_W ≤ 2P_Λ`, (4.3), (4.4) | 8 | готово: `CurvePhi`, `CurveConformal`, `CurvePreimage`, `Balayage`, `DensitySum` |
| 13 | §4.2 | (4.5), (4.6) | 8 | готово: `CurveDomain`, `CurveDecay`, `Density`, `DensitySum` |
| 14 | §4.3 | лемма 4.1 | 8 | готово: `Masses`, `MassesPoisson`, `Measure` |
| 15 | §4.3 | завершение доказательства теоремы 1.2, (1.5) | 8 | готово: `MeasureKernel`, `MeasureNorm`, `Completion`, `CompletionMain` |
| 16 | §5.1 | вес `Ψ`, (5.2), (5.3) | 12 | готово: `WeightSet`, `WeightLog`, `WeightPsi`, `WeightCutoff` |
| 17 | §5.2 | решение `∂̄`-уравнения, задача (5.1) | 12 | готово: `Hormander*`, `Dbar*`, `InterpolationSource`, `InterpolationZeros`, `InterpolationSolution`, `Interpolation` |
| 18 | §5.2 | второе доказательство включения | 12 | готово: `InterpolationSymm`, `InterpolationInclusion` |
| 19 | §6.1 | (6.1), лемма 6.1 | 9 | готово: `JostBounds`, `Perturb*`, `Spectrum` |
| 20 | §6.2 | предложение 6.2 | 9 | готово: `Single*`, `LocalZero` |
| 21 | §6.2 | два примера после предложения 6.2 | 9 | готово: `ExamplesPower`, `ExamplesLog` |
| 22 | §6.3 | точность в теореме 1.3 | 10 | готово: `Blocks*` |
| 23 | приложение A | теорема A.1 | 11 | готово: `SignParity`, `Flip`, `EigenFlip`, `EigenMain` |
| 24 | приложение A | теорема A.2 | 11 | готово: `EigenMain` |

Сверх этого доказываются цитируемые результаты, на которых держатся рассуждения: теорема A вместе с
вариантом для собственных значений (этапы 1–4), отсутствие сингулярного множителя у `I` (этап 6),
оценка Хёрмандера (этап 12).

## 3. Решения о формулировках

1. Потенциал — функция `ℝ → ℝ`, важны только её значения на `(0,∞)` почти всюду.
   `supportEnd q = ℓ(q)`; при `q = 0` это `0`.
2. `q ∈ L²`, поэтому решение задаётся парой `(f, f')` непрерывных на `[0,∞)` функций, связанных
   интегральными равенствами (`IsSolution`).
3. `jostFunction` выбирается через `Classical.epsilon`; `jostFunction_spec` утверждает существование и
   единственность, так что выбор ничего не скрывает.
4. В рукописи краевое условие в нуле не названо. Из определения `w(z) = ψ(0,z)` следует, что это
   условие Дирихле; оно и стоит в `IsEigenvalue`.
5. Мультимножество — функция кратности `S : ℂ → ℕ`. Плотность `P_S` принимает значения в `[0,∞]`,
   поэтому расходимость не превращается в ложный нуль. В `Q` берётся `toReal`; точки, где `P_S = ∞`,
   отдельно исключены условием `P_S < ∞` почти всюду в `full_iff`, `full_of_simple` и `eigen_iff`
   (журнал, п. 7).
6. Условие «дискретное» в теоремах 1.1 и 1.2 опущено: оно следует из каждой стороны
   эквивалентности (для теоремы 1.1 — вместе с условием `P_S < ∞` почти всюду из п. 5). Симметричность в `full_iff` оставлена, как в рукописи.
7. `strip_lower` сформулирована без условия на собственные значения (замечание в приложении A) и для
   любого вещественного `C`.
8. В лемме 6.1 последовательность `a_j = πk_j` индексирована произвольным типом, так что конечный
   случай, бесконечный случай и группы из §6.3 покрыты одной теоремой.
9. `interpolation_inclusion` утверждает то, чего нет в `incl_iff`: `b = 0` и носитель плотности в
   `[σ−τ, σ+τ]`. Так второе доказательство видно и на уровне формулировок.

## 4. Этапы

Главный риск — этап 3 (обратная задача), затем этап 12 (оценка Хёрмандера). Этап 3 идёт рано.
Имена модулей ориентировочные.

| Этап | Модули | Результат |
|---|---|---|
| 0 | `Basic` | проверка определений: `q = 0` даёт `w = 1`, `ℓ = 0`; свойства `supportEnd`, `poisson` |
| 1 | `Primitive`, `Volterra`, `Jost`, `Wronskian`, `Eigenvalues` | `jostFunction_spec`, `isEigenvalue_iff`, `noEigenvalues_iff`, `regular_solution`; нули `w` в `ℂ₊` и на `ℝ`, знаки (A.1) |
| 2 | `ContourShift`, `PaleyWiener`, `Rational` | признак (2.2), умножение (2.3), прямая часть (2.1) |
| 3 | `Pairing`, `Residues`, `Line*`, `Marchenko*`, `WeakLimit` | потенциал по `F` |
| 4 | `Uniqueness`, `JostPW`, `AxisSign`, `TheoremA`, `ExpType` | `jost_iff`, `jost_iff_eigen`, `jost_injective`, `jost_type` |
| 5 | `StripLower` | `strip_lower` |
| 6 | `Blaschke`, `InnerFactor`, `Phase`, `FullNecessity` | `phase_derivative`, необходимость в 1.1, `resonances_infinite` |
| 7 | `HalfLineFourier`, `Reconstruct`, `FullMain`, `Simple` | `full_iff`, `full_unique`, `full_of_simple` |
| 8 | `Curve`, `Balayage`, `Density`, `Masses`, `Measure`, `Completion` | лемма 4.1, `incl_iff`, `incl_length` |
| 9 | `Perturb`, `Spectrum`, `LocalZero`, `Single`, `Examples` | `realize`, `single`, `example_power`, `example_log` |
| 10 | `Blocks` | `strip_sharp` |
| 11 | `SignParity`, `Eigen` | `eigen_iff`, `eigen_unique`, `incl_eigen_iff` |
| 12 | `Weight`, `Dbar`, `Hormander`, `Interpolation`, `InterpolationMain` | `interpolation`, `interpolation_inclusion` |
| 13 | — | подготовка к подаче (раздел 5) |

Зависимости: 1 и 2 независимы; 3 требует 1 и 2; 4 требует 3; 5, 6 требуют 4; 7 требует 6; 8 требует
5 и 7; 9 требует 4; 10 требует 9; 11 требует 7 и 8; 12 требует только 4 и `Blaschke` (модули этапа 8
не импортировать).

## 5. Подготовка к подаче

- Перечитать действующие
  [правила](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) и
  [шаблон](https://github.com/PalomarRegistry/PalomarTemplate). Инфраструктура взята из проекта
  Froese, который сверен с ними 23.12.2026.
- `python3 scripts/generate-statements.py --final --check` — нет `pending`.
- `python3 scripts/check-lean-sources.py`, `scripts/check-project.sh`,
  `scripts/verify-comparator.sh`, `ruby scripts/validate-formalization.rb`.
- `docbuild`: сборка документации (`cd docbuild && lake build HalfLine:docs`).
- Все строки раздела 2 закрыты; каждая формулировка `Challenge.lean` ещё раз сверена с рукописью.
- Заполнить `formalization.yaml` окончательно, обновить README.
- `Challenge.lean` длиннее 300 строк (порог предупреждения Palomar, не запрет).

## 6. Вопросы к пользователю

1. В рукописи, в разделе «AI disclosure», остался пустой `\cite{}` на формализацию. Заполнить его
   можно, когда появится публичный репозиторий.

## 7. Состояние

| Этап | Состояние | Коммит, примечания |
|---|---|---|
| настройка репозитория | готово | каркас собирается, 26 формулировок в `pending` |
| 0 | готов | `Potential`; `jostFunction_zero` в `Jost` |
| 1 | готов | `Jost`, `JostDecay`, `Eigenvalues`, `JostBounds`, `JostData`; доказаны `jostFunction_spec`, `isEigenvalue_iff`, `noEigenvalues_iff`, `regular_solution` |
| 2 | готов | `Plancherel`, `LaplaceDecay`, `HalfPlane`, `PaleyWiener`, `PaleyWienerCriterion`, `PaleyWienerRational` |
| 3 | готов | контурная форма уравнения Марченко (`Marchenko*`, `Line*`, `Residues`, `WeakLimit`) |
| 4 | готов | `Uniqueness`, `JostPW`, `AxisSign`, `TheoremA`, `ExpType` |
| 5 | готов | `StripLower` |
| 6 | готов | `FullNecessity`, `Phase` |
| 7 | готов | `FullMain`, `Simple` |
| 8 | готов | `CompletionMain`, `InclNecessity` |
| 9 | готов | `PerturbMain`, `Single`, `ExamplesPower`, `ExamplesLog` |
| 10 | готов | `Blocks` |
| 11 | готов | `EigenMain` |
| 12 | готов | `InterpolationInclusion`; модули этапа 8 не импортируются (проверено по графу импортов) |
| 13 | готов к подаче | правила Palomar перечитаны 25.12.2026, скрипты совпадают с шаблоном; `check-project.sh --final`, `verify-comparator.sh` (три ядра), `docbuild` проходят. Публикация и отправка — только по запросу пользователя |

## 8. Журнал решений

1. 25.12.2026. Lean, Mathlib, скрипты и CI взяты из `../froese conjecture` без изменения версий.
2. 25.12.2026. Решение пользователя: в формализацию входят все доказательства рукописи. Поэтому
   раздел 5 и приложение A входят в объём, а теорема A доказывается, а не принимается гипотезой.
3. 25.12.2026. По решению пользователя численная проверка маршрута обратной задачи при подготовке
   не проводилась. Формулы этапа 3 выведены вручную.
4. 25.12.2026. Решения пользователя: Ю. Белов согласен на Apache-2.0 для рукописи (`NOTICE`); авторы
   формализации — Yurii Belov и Pavel Gubkin; формализация ведётся автономно моделью Opus 5.6.
5. 25.12.2026. Этапы 5–12 зависят от этапов 1–4 только через формулировки, поэтому этапы 2+5+7, 6+11,
   8, 9+10 и 12 ведутся параллельно субагентами с заглушками формулировок вне репозитория; этапы
   0, 1, 3, 4 и сборка — в основной сессии. В репозиторий попадают только файлы без `sorry`.
6. 25.12.2026. Имена доказанных в `HalfLine/` теорем из `Challenge.lean` имеют суффикс `_main`.
7. 25.12.2026. Исправлена ошибка черновика формулировок. В `phaseQ` стоит `(poisson S x).toReal`, и
   значение `P_S = ∞` превращалось в нуль. Если `S` накапливается к отрезку вещественной оси, то
   `P_S = ∞` на этом отрезке, и `full_iff` (⇐), `full_of_simple`, `eigen_iff` (⇐) были неверны (пример:
   резонансы потенциала плюс всё более густые мелкие точки под `(−1,1)`). В рукописи `Q = ∞` там же, и
   (1.3) не выполнено. В эти три теоремы явно добавлено условие `P_S < ∞` почти всюду, которое в
   рукописи входит в (1.3). Смысл теорем рукописи не меняется; проверить пользователю.
8. 25.12.2026. Этап 3 выполнен не через ядро `P(x,s)`, а в контурной форме: уравнение Марченко
   записано для функции `a(x,k)` на прямой `Im l = Y`, где `F` не имеет нулей. Так не нужны ядро `Ω`,
   его гладкость и класс `H¹`. Потенциал в общем случае — слабый предел потенциалов гладких
   плотностей в `L²` (подробнее в `blueprint/route.md`).
9. 25.12.2026. Все 26 теорем `Challenge.lean` доказаны; `#print axioms` даёт только `propext`,
   `Classical.choice`, `Quot.sound`. Строки раздела 2 сверены с текстом рукописи по модулям. В (4.2)
   вместо `P_W ≤ 2P_Λ` доказано `P_W ≤ 3P_Λ`: другие абсолютные константы, на результат не влияет.
