module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The state of one input: a hidden function on the wall of a subcell and
a private change of the letter at the origin. One level removes the low
part and applies the exact block step to both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference NonGaussian
open Critical Stress.Fixed Stress.Fixed.Construction
open Meet
open Meet.Reading (Hilbert)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {A : Type} [Fintype A] {E : Type*} [NormedAddCommGroup E]

/-- Admissible private changes at one level. -/
structure Change (𝒱 : Set (Ω → A → ℝ)) (ℓ : ℕ) : Prop where
  bounded : ∀ V ∈ 𝒱, ∀ a, IsBoundedObservable fun σ => V σ a
  support : ∀ V ∈ 𝒱, ∀ a, DependsOn (fun σ => V σ a) (box ℓ : Set Site)
  zero : ∀ V ∈ 𝒱, ∀ σ, ∑ a, V σ a = 0

/-- Everything which is used about the levels of one true report chain. The
classes `𝒳` and `𝒱` contain the symmetries and the regularity. -/
structure Course (ν : ProbabilityMeasure Ω) {m : ℕ} (K : Channel (width m) A) (c : Law A) (q : ℕ)
    (ℓ t u v s : ℕ → ℕ) (U : ℕ → Sensor Ω A) (C η : ℝ) (low : ℕ → E → Ω → ℝ)
    (coef : ℕ → (Ω → ℝ) → E) (𝒳 : Set (Ω → ℝ)) (𝒱 : ℕ → Set (Ω → A → ℝ)) (n : ℕ) : Prop where
  steps : Steps m q t u v
  cells : Cells m ℓ t u
  interior : Mixing.Interior K
  coarse : ∀ l < n, Coarse (U l) K (U (l+1))
  repeated : ∀ l ≤ n, ∀ e σ i, (U l).read (θ (width (ℓ l) • e) σ) i = (U l).read σ (e+i)
  inner : ∀ l ≤ n, Inner (U l) (ℓ l) (s l)
  slack : ∀ l, 2*u l ≤ s l ∧ s l ≤ ℓ l
  removal : ∀ l < n, Removal 𝒳 (u l) (v l) C η (low l) (coef l)
  change : ∀ l ≤ n, Change (𝒱 l) (ℓ l)
  outward : ∀ l < n, ∀ V ∈ 𝒱 l, ∀ a, IsBoundedObservable fun σ =>
    outward (U l) K (fun e => θ (width (ℓ l) • e)) V σ a
  shrink : ∀ l < n, ∀ V ∈ 𝒱 l, size 1 (reach (ℓ (l+1))) (total fun σ a => fromWall (ℓ (l+1))
    (fun τ => Spin.outward (U l) K (fun e => θ (width (ℓ l) • e)) V τ a) σ) ≤
      1/2*size 1 (reach (ℓ l)) (total V)
  hidden : ∀ l < n, ∀ X ∈ 𝒳, DependsOn X (box (u l) : Set Site) →
    descend m (t l) (u (l+1)) (low l) (coef l X) X ∈ 𝒳
  private_ : ∀ l < n, ∀ X ∈ 𝒳, DependsOn X (box (u l) : Set Site) → ∀ V ∈ 𝒱 l,
    nextChange (U l) (U (l+1)) K c (ℓ l) (ℓ (l+1)) (u (l+1)) (t l)
      (fun σ => X σ-low l (coef l X) σ) V ∈ 𝒱 (l+1)

variable {ν : ProbabilityMeasure Ω} {m : ℕ} {K : Channel (width m) A} {c : Law A} {q : ℕ}
    {ℓ t u v s : ℕ → ℕ} {U : ℕ → Sensor Ω A} {C η : ℝ} {low : ℕ → E → Ω → ℝ}
    {coef : ℕ → (Ω → ℝ) → E} {𝒳 : Set (Ω → ℝ)} {𝒱 : ℕ → Set (Ω → A → ℝ)} {n : ℕ}

/-- The hidden function and the private change after `j` levels. -/
def evolve (K : Channel (width m) A) (c : Law A) (ℓ t u : ℕ → ℕ) (U : ℕ → Sensor Ω A)
    (low : ℕ → E → Ω → ℝ) (coef : ℕ → (Ω → ℝ) → E) (X : Ω → ℝ) (V : Ω → A → ℝ) :
    ℕ → (Ω → ℝ) × (Ω → A → ℝ)
  | 0 => (X,V)
  | l+1 =>
    let S := evolve K c ℓ t u U low coef X V l
    (descend m (t l) (u (l+1)) (low l) (coef l S.1) S.1,
      nextChange (U l) (U (l+1)) K c (ℓ l) (ℓ (l+1)) (u (l+1)) (t l)
        (fun σ => S.1 σ-low l (coef l S.1) σ) S.2)

theorem Course.member (h : Course ν K c q ℓ t u v s U C η low coef 𝒳 𝒱 n) {X : Ω → ℝ} {V : Ω → A → ℝ}
    (hX : X ∈ 𝒳) (hb : IsBoundedObservable X) (hs : DependsOn X (box (u 0) : Set Site))
    (hV : V ∈ 𝒱 0) (l : ℕ) (hl : l ≤ n) :
    let S := evolve K c ℓ t u U low coef X V l
    S.1 ∈ 𝒳 ∧ IsBoundedObservable S.1 ∧ DependsOn S.1 (box (u l) : Set Site) ∧ S.2 ∈ 𝒱 l := by
  induction l with
  | zero => exact ⟨hX,hb,hs,hV⟩
  | succ l ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    have hr := h.removal l (by omega)
    have hY : IsBoundedObservable fun σ => (evolve K c ℓ t u U low coef X V l).1 σ-
        low l (coef l (evolve K c ℓ t u U low coef X V l).1) σ := h₂.sub (hr.bounded _)
    have hYs : DependsOn (fun σ => (evolve K c ℓ t u U low coef X V l).1 σ-
        low l (coef l (evolve K c ℓ t u U low coef X V l).1) σ) (box (v l) : Set Site) :=
      fun σ τ e => congrArg₂ (· - ·) (h₃.mono (Finset.coe_subset.mpr
        (Cut.box_subset (h.steps.larger l))) e) (hr.support _ e)
    have hG := gather_bounded (t l) m hY
    exact ⟨h.hidden l (by omega) _ h₁ h₃,hG.gibbsAverage _,wall_support hG.1
      (gather_support hYs (h.steps.inside l)) (h.steps.positive _) le_rfl,
      h.private_ l (by omega) _ h₁ h₃ _ h₄⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

/-- The letter vector of the state, step by step. The low vectors `Λ` read
the low functions on the same grid. -/
theorem Course.reads (h : Course ν K c q ℓ t u v s U C η low coef 𝒳 𝒱 n) {p : ℕ → Letters A}
    (hp : ∀ i, Homogeneous (p i)) (hpos : ∀ i S x, 0 < entries (p i) S x)
    (hk : ∀ i < n, K.push (p i) = p (i+1)) (hg : IsGibbsState betaChi ν)
    (hT : ∀ e, MeasurePreserving (θ e) ν.toMeasure ν.toMeasure)
    {Λ : ∀ i, E → Hilbert (p i)}
    (hΛ : ∀ i < n, ∀ x, Reads (U i) ν (Λ i x) (spread (grid (t i) m) (low i x)) fun _ _ => 0)
    {X : Ω → ℝ} {V : Ω → A → ℝ} (hX : X ∈ 𝒳) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box (u 0) : Set Site)) (hV : V ∈ 𝒱 0) (W : ∀ i, Hilbert (p i))
    (h₀ : Reads (U 0) ν (W 0) (spread (grid (t 0) m) X) V)
    (hW : ∀ i (hi : i < n), W (i+1) = Carrier.advance (hp i) (hpos i) (hk i hi)
      (W i-Λ i (coef i (evolve K c ℓ t u U low coef X V i).1))) (l : ℕ) (hl : l ≤ n) :
    Reads (U l) ν (W l) (spread (grid (t l) m) (evolve K c ℓ t u U low coef X V l).1)
      (evolve K c ℓ t u U low coef X V l).2 := by
  induction l with
  | zero => exact h₀
  | succ l ih =>
    have hln : l < n := by omega
    have h₁ := ih hln.le
    obtain ⟨hm,hbd,hsp,hch⟩ := h.member hX hb hs hV l hln.le
    let S := evolve K c ℓ t u U low coef X V l
    let x := coef l S.1
    have hr := h.removal l hln
    have hclass := h.change l hln.le
    have ht : 0 < t l := by
      have := h.steps.spaced l
      have := h.steps.positive l
      exact Nat.pos_of_ne_zero fun h₀ => by simp only [h₀,Nat.zero_mul] at *; omega
    have hz : ∀ a : A, IsBoundedObservable fun _ : Ω => (0:ℝ) := fun _ =>
      .of_continuous continuous_const
    have h₂ := (hΛ l hln x).smul (-1)
    have hlow : Bounded (A := A) (spread (grid (t l) m) (low l x)) fun _ _ => 0 :=
      ⟨spread_bounded _ (hr.bounded x),hz⟩
    have h₃ := h₁.add h₂ ⟨spread_bounded _ hbd,hclass.bounded _ hch⟩ (hlow.smul (-1))
    have he : (fun σ => spread (grid (t l) m) S.1 σ+-1*spread (grid (t l) m) (low l x) σ) =
        spread (grid (t l) m) fun σ => S.1 σ-low l x σ := by
      funext σ
      unfold spread
      rw [sum_sub_distrib]
      ring
    have he' : (fun σ a => S.2 σ a+-1*(0:ℝ)) = S.2 := by
      funext σ a
      ring
    rw [neg_one_smul,← sub_eq_add_neg] at h₃
    change Reads (U l) ν (W l-Λ l x) (fun σ => spread (grid (t l) m) S.1 σ+
      -1*spread (grid (t l) m) (low l x) σ) (fun σ a => S.2 σ a+-1*(0:ℝ)) at h₃
    rw [he,he'] at h₃
    have hnext := h.cells.next l
    have hcell := h₃.cell (U' := U (l+1)) (s' := s (l+1)) (r' := u (l+1)) (ℓ := ℓ l) ht
      (hbd.sub (hr.bounded x)) (hclass.bounded _ hch) (hclass.zero _ hch) hg h.interior (hp l)
      (hpos l) (hk l hln) (h.coarse l hln) hT (h.repeated l hln.le)
      (hnext ▸ h.inner (l+1) hl) (h.slack (l+1)).1 (h.steps.positive _)
      (hnext ▸ (h.slack (l+1)).2) c (h.outward l hln _ hch)
    rw [hW l hln,h.cells.grid l]
    rw [← hnext] at hcell
    exact hcell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
