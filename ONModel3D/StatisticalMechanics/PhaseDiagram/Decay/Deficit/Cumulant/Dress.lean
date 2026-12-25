module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Branch
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Separate

/-! The readings attached to a state of the merging and their invariants, section 四 of
research/phase-diagram/work/deficit-merge.md. The calculus of the readings is abstract: a class
of functions with a Lipschitz constant, closed under shifts, sums, cut-offs and products. The
readings may depend on a finite parameter, over which the values are summed with signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset MeasureTheory

/-- The cube with the centre `y` and the radius `r`. -/
def ball (y : Site) (r : ℕ) : Set Site := {z | ∀ c, |z c - y c| ≤ (r:ℤ)}

/-- A class of bounded readings with constants, and a filtration by sets of sites. -/
structure Calculus {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  move : Site → Ω → Ω
  measure : ∀ z, MeasurePreserving (move z) μ μ
  move_zero : ∀ ω, move 0 ω = ω
  move_comm : ∀ z w ω, move z (move w ω) = move w (move z ω)
  field : Set Site → MeasurableSpace Ω
  field_le : ∀ A, field A ≤ ‹MeasurableSpace Ω›
  field_mono : ∀ {A B}, A ⊆ B → field A ≤ field B
  field_move : ∀ {A : Set Site} {F : Ω → ℝ} (z : Site), Measurable[field A] F →
    Measurable[field {y | y - z ∈ A}] fun ω => F (move z ω)
  Lip : ℝ → (Ω → ℝ) → Prop
  tame : ∀ {a F}, Lip a F → Tame F
  mono : ∀ {a b F}, a ≤ b → Lip a F → Lip b F
  zero : Lip 0 fun _ => 0
  shift : ∀ {a F} (z : Site), Lip a F → Lip a fun ω => F (move z ω)
  add : ∀ {a b F G}, Lip a F → Lip b G → Lip (a+b) fun ω => F ω + G ω
  smul : ∀ {a F} (c : ℝ), Lip a F → Lip (|c| * a) fun ω => c * F ω
  sub_const : ∀ {a F} (c : ℝ), Lip a F → Lip a fun ω => F ω - c
  clip : ∀ {a F} (T : ℝ), 0 ≤ T → Lip a F → Lip a (clip T F)
  mul : ∀ {a b A B F G}, Lip a F → Lip b G → (∀ ω, |F ω| ≤ A) → (∀ ω, |G ω| ≤ B) →
    Lip (A * b + B * a) fun ω => F ω * G ω

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The readings of the labels: the coefficient, the functions, their averages, their constants
and the numbers of merged labels. -/
structure Dress (ι Ω 𝒰 : Type) where
  coef : 𝒰 → ℝ
  read : 𝒰 → ι → Ω → ℝ
  filter : ι → Site →₀ ℝ
  lip : ι → ℝ
  count : ι → ℕ

/-- A new reading without an average at one label. -/
def Dress.set [DecidableEq ι] (D : Dress ι Ω 𝒰) (i : ι) (F : 𝒰 → Ω → ℝ) (a : ℝ) (m : ℕ) :
    Dress ι Ω 𝒰 :=
  ⟨D.coef, fun u => Function.update (D.read u) i (F u),
    Function.update D.filter i (Finsupp.single 0 1), Function.update D.lip i a,
    Function.update D.count i m⟩

/-- The averaged readings with the fixed insertion. -/
def Dress.eval (D : Dress ι Ω 𝒰) (move : Site → Ω → Ω) (Z : Ω → ℝ) (u : 𝒰) : Option ι → Ω → ℝ
  | none => Z
  | some i => avg move (D.filter i) (D.read u i)

/-- The number of labels which count for a block, the fixed insertion counts once. -/
def load (m : ι → ℕ) (C : Finset (Option ι)) : ℕ := ∑ k ∈ C, k.elim 1 m

/-- The signed sum of the products of cumulants. -/
def value [Fintype 𝒰] [DecidableEq ι] (μ : Measure Ω) (move : Site → Ω → Ω) (Z : Ω → ℝ) (a : 𝒰 → ℝ)
    (B : Finset (Finset (Option ι))) (D : Dress ι Ω 𝒰) : ℝ :=
  ∑ u, a u * (D.coef u * ∏ C ∈ B, cum μ (D.eval move Z u) C)

/-- The data of the merging. The numbers of a layer are the radius, the size of an averaged
reading, the cut-off, its exponent, and the gain of a separated label. -/
structure Tower (ι Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) where
  frame : Frame ι
  model : Calculus μ
  extra : Ω → ℝ
  extraField : MeasurableSpace Ω
  label : ℕ
  last : ℕ
  norm : ℝ
  kernel : ℕ → Site →₀ ℝ
  radius : ℕ → ℕ
  size : ℕ → ℝ
  cut : ℕ → ℝ
  deep : ℕ → ℕ
  gain : ℕ → ℝ

namespace Tower

variable (S : Tower ι Ω μ)

/-- The field which contains all readings of a label in a layer. -/
@[instance_reducible] def home (j : ℕ) : Option ι → MeasurableSpace Ω
  | none => S.extraField
  | some i => S.model.field (ball (S.frame.point i) (3 * S.label * S.radius j))

/-- The price of an edge. -/
def pay (j : ℕ) : ℝ := 16 * S.cut j * S.norm ^ 2

/-- The weight of a state. -/
def weight [Fintype ι] (s : State ι) : ℝ :=
  (∏ l ∈ range (S.last + 1), S.pay l ^ s.edge l) * ∏ i, S.size (s.time i)

/-- The size of a reading. -/
def height (s : State ι) (D : Dress ι Ω 𝒰) (i : ι) : ℝ := D.lip i * S.norm * S.size (s.time i)

/-- The hypotheses on the data. -/
structure Good [DecidableEq ι] : Prop where
  extra_tame : Tame S.extra
  extra_square : ∫ ω, S.extra ω ^ 2 ∂μ ≤ 1
  extra_le : S.extraField ≤ ‹MeasurableSpace Ω›
  extra_field : Measurable[S.extraField] S.extra
  label : 1 ≤ S.label
  norm : 1 ≤ S.norm
  near : ∀ j, S.frame.near j ≤ S.radius j
  radius : ∀ j, 3 * S.radius j ≤ S.radius (j+1)
  kernel : ∀ j z, z ∈ (S.kernel j).support → ∀ c, |z c| ≤ (S.radius j : ℤ)
  bound : ∀ j, ∑ z ∈ (S.kernel j).support, |S.kernel j z| ≤ S.norm
  size_pos : ∀ j, 0 < S.size j
  size_anti : Antitone S.size
  moment : ∀ j, 1 ≤ j → j ≤ S.last → ∀ a F, 0 < a → S.model.Lip a F → ∫ ω, F ω ∂μ = 0 →
    Mom μ (a * S.norm * S.size j) (avg S.model.move (S.kernel j) F)
  cut : ∀ j, 1 ≤ S.cut j
  deep : ∀ j, (1 + S.deep j) * (2 * S.label : ℕ) * 3 ≤ S.cut j
  gain_pos : ∀ j, 0 < S.gain j
  gain_le : ∀ j, S.gain j ≤ 1
  separate : ∀ j r, 1 ≤ r → r ≤ j → j ≤ S.last → ∀ C i, some i ∈ C → S.frame.free j C i →
    ∀ C' ⊆ C.erase (some i), ∀ (F : Ω → ℝ) (A : ℝ), Measurable[S.home j (some i)] F →
      (∀ ω, |F ω| ≤ A) → ∀ (G : Option ι → Ω → ℝ) (B : Option ι → ℝ),
        (∀ k ∈ C', Measurable[S.home j k] (G k) ∧ 0 ≤ B k ∧ ∀ ω, |G k ω| ≤ B k) →
          |∫ ω, (F ω - avg S.model.move (S.kernel r) F ω) * ∏ k ∈ C', G k ω ∂μ| ≤
            S.gain j * (A * ∏ k ∈ C', B k)

/-- The invariants of one label at the position `x` with the last update in the layer `r`. The
reading has the radius `3 m - e` and its average the radius `3 m - e'`, for `m` merged labels, in
units of the radius of the layer `j`. -/
structure Entry (j e e' r : ℕ) (x : Site) (a : ℝ) (m : ℕ) (θ : Site →₀ ℝ) (F : 𝒰 → Ω → ℝ) :
    Prop where
  time : r ≤ j
  pos : 0 < a
  lip : ∀ u, S.model.Lip a (F u)
  mean : ∀ u, ∫ ω, F u ω ∂μ = 0
  filter : θ = Finsupp.single 0 1 ∨ 1 ≤ r ∧ θ = S.kernel r
  moment : ∀ u, Mom μ (a * S.norm * S.size r) (avg S.model.move θ (F u))
  count : 1 ≤ m
  home : ∀ u, Measurable[S.model.field (ball x ((3 * m - e) * S.radius j))] (F u)
  home' : ∀ u, Measurable[S.model.field (ball x ((3 * m - e') * S.radius j))]
    (avg S.model.move θ (F u))

/-- The invariants of a state and its readings in the layer `j`. The labels in `H` keep the
readings `start`, all other data do not depend on the parameter. -/
structure Valid [Fintype ι] [DecidableEq ι] (H : Finset ι) (start : 𝒰 → ι → Ω → ℝ) (A : ℝ)
    (j e e' : ℕ) (s : State ι) (D : Dress ι Ω 𝒰) : Prop where
  family : Family s.blocks
  entry : ∀ i, S.Entry j e e' (s.time i) (S.frame.point i) (D.lip i) (D.count i) (D.filter i)
    fun u => D.read u i
  total : ∑ C ∈ s.blocks, load D.count C ≤ S.label
  budget : ∀ u, |D.coef u| * ∏ C ∈ s.blocks, mass (S.height s D) C ≤ A * S.weight s
  keep : ∀ i ∈ H, ∀ u, D.read u i = start u i
  same : ∀ i ∉ H, ∀ u u', D.read u i = D.read u' i
  coef : ∀ u u', D.coef u = D.coef u'

end Tower

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
