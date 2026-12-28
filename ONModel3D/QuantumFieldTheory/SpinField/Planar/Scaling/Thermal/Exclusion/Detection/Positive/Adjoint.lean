module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Dual

/-! Both ends from one local operator. The final radial contraction
is common to all widths at the forward end. Its normalization is
only required on the unit ground vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Selection.Threshold (Fiber)
open Mixing (Resolution SimpleBottom reflection)
open Delete
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ ψ : P.Charge}

/-- A disk and its adjoint, with the physical heat limits on the two
vacuum legs of the same signed lattice operators. -/
structure AdjointDisk (P : Fiber) (χ ψ : P.Charge) (l : Filter ι) (N : ι → ℕ) where
  x : Resolution P
  y : Resolution P
  D : P.E →L[ℝ] P.E
  direct : P.project χ (x.state 0) = x.state 0
  back : P.project ψ (y.state 0) = y.state 0
  positive : x.state 0 ∈ P.positive
  nonzero : x.state 0 ≠ 0
  scale : (2:ℝ)^(P.bottom χ) * ‖D (P.ground χ)‖ = 1
  realization : ∀ᶠ j in atTop, ∃ b : Board l N (Axial.width j),
    b.Resolves b.signed x D ∧ ∃ E, b.Resolves (b.conjugate b.signed) y E

namespace AdjointDisk

variable (A : AdjointDisk P χ ψ l N)

/-- Matrix elements and the adjoint are retained on the full
countable test table, including any tests needed for later insertions. -/
def Retains (s : ℝ) (j : ℕ) (K : Board.Patch N (Axial.width j)) : Prop :=
  ∃ (b : Board l N (Axial.width j)) (E : P.E →L[ℝ] P.E)
    (J : Board.Patch N (Axial.width j)) (T : ∀ i, Square.Map (size (Axial.width j) (N i)))
    (hs : 0 ≤ s),
    b.Resolves b.signed A.x A.D ∧ b.Resolves (b.conjugate b.signed) A.y E ∧
    (∀ i, K i = (J i).scaled hs) ∧ b.Fitted J T b.signed ∧
    ∀ k, Tendsto (fun i => dist ((b.B i).act (T i) (b.v k i))
      (b.signed i (b.v k i))) l (𝓝 0) ∧
    Tendsto (fun i => dist (ContinuousLinearMap.adjoint ((b.B i).act (T i)) (b.v k i))
      (ContinuousLinearMap.adjoint (b.signed i) (b.v k i))) l (𝓝 0)

def ImplementsDisk (s : ℝ) (K : Family N Axial.width) : Prop :=
  ∀ᶠ j in atTop, A.Retains s j (K j)

def Row (s M : ℝ) (j : ℕ) (K : Board.Patch N (Axial.width j)) : Prop :=
  Board.Records l N (Axial.width j) (rescale s A.x) K M ∧
  Board.Records l N (Axial.width j) (rescale s A.y) (Board.adj K) M ∧
  A.Retains s j K ∧ ∀ m : ℕ, 3 ≤ m+j →
    Tendsto (fun i => reflection (read _ (K i)) (read _ (K i)) (2^m * N i)) l
      (𝓝 (‖A.D ((rescale s A.x).state (m+j))‖^2))

theorem rows (hn : Tendsto N l atTop) {s M : ℝ} (hs : 0 ≤ s) (hm : s ≤ M) :
    ∃ K : Family N Axial.width, ∀ᶠ j in atTop, A.Row s M j (K j) := by
  have h : ∀ᶠ j in atTop, ∃ K, A.Row s M j K := by
    filter_upwards [A.realization] with j hj
    obtain ⟨b,hx,E,hy⟩ := hj
    obtain ⟨K,T,hT,hv⟩ := b.clamp.realize (size_large (Axial.width_pos j) hn) b.cyclic
    have hK : b.Fitted K T b.signed := ⟨hT,(hv 0).1,(hv 0).2⟩
    have h₁ := (hK.records hn (Axial.width_pos j) hx).scaled hs hm
    have h₂ := (hK.dual.records hn (Axial.width_pos j) hy).scaled hs hm
    refine ⟨fun i => (K i).scaled hs,h₁,h₂,
      ⟨b,E,K,T,hs,hx,hy,fun _ => rfl,hK,hv⟩,fun m h₃ => ?_⟩
    change Tendsto _ l (𝓝 (‖A.D (s • A.x.state (m+j))‖^2))
    rw [map_smul,norm_smul,Real.norm_of_nonneg hs,mul_pow]
    exact ((hK.axial hn hx m h₃).const_mul _).congr fun i => (reflected_scaled (K i) hs _).symm
  have h' (j : ℕ) : ∃ K, (∃ J, A.Row s M j J) → A.Row s M j K := by
    by_cases g : ∃ J, A.Row s M j J
    · obtain ⟨J,hJ⟩ := g
      exact ⟨J,fun _ => hJ⟩
    · exact ⟨fun _ => ⟨fun _ => 0,continuous_const,fun _ => le_rfl⟩,
        fun hg => (g hg).elim⟩
  choose K hK using h'
  exact ⟨K,h.mono hK⟩

theorem select (hn : Tendsto N l atTop) (hs : SimpleBottom P χ) (hd : 0 ≤ P.bottom ψ) :
    ∃ s > (0:ℝ), ∃ M > (0:ℝ), ∃ K : Family N Axial.width,
      Point P χ l atTop N Axial.width (rescale s A.x) K M ∧
      Preparation P ψ l atTop N Axial.width (Axial.conjugate K) M ∧
      Axial.Calibrated l N (rescale s A.x) χ K A.D ∧ A.ImplementsDisk s K := by
  obtain ⟨c,hc,he⟩ := chosen (A.x.component A.direct) hs A.positive A.direct A.nonzero
  have hi := inv_pos.mpr hc
  let M := max c⁻¹ (max ‖(rescale c⁻¹ A.x).state 0‖ ‖(rescale c⁻¹ A.y).state 0‖)
  have hm : c⁻¹ ≤ M := le_max_left ..
  have h₁ : ‖(rescale c⁻¹ A.x).state 0‖ ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : ‖(rescale c⁻¹ A.y).state 0‖ ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K,hK⟩ := A.rows hn hi.le hm
  have hg : P.project ψ ((rescale c⁻¹ A.y).state 0) = (rescale c⁻¹ A.y).state 0 := by
    change P.project ψ (c⁻¹ • A.y.state 0) = c⁻¹ • A.y.state 0
    rw [map_smul,A.back]
  refine ⟨c⁻¹,hi,M,hi.trans_le hm,K,⟨?_,?_,h₁,hK.mono fun _ h => h.1⟩,
    ⟨?_,?_⟩,⟨A.scale,hK.mono fun _ h => h.2.2.2⟩,hK.mono fun _ h => h.2.2.1⟩
  · change P.project χ (c⁻¹ • A.x.state 0) = c⁻¹ • A.x.state 0
    rw [map_smul,A.direct]
  · change A.x.mode (P.bottom χ) = _ at he
    change c⁻¹ • A.x.mode (P.bottom χ) = _
    rw [he,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  · exact hK.mono fun _ hj => hj.2.1.1.mono fun _ hi => hi.1
  · exact hK.mono fun _ hj => hj.2.1.expansion hg hd h₂

theorem coupled (hn : Tendsto N l atTop) (hs : SimpleBottom P χ)
    (he : P.bottom ψ = P.bottom χ) (hd : 0 ≤ P.bottom χ) (ht : Current.BoundedTwist) :
    ∃ s > (0:ℝ), ∃ M > (0:ℝ), ∃ (K : Family N Axial.width) (Q : ℝ × ℕ × ι → Wall.Pair),
      Point P χ l atTop N Axial.width (rescale s A.x) K M ∧
      Preparation P ψ l atTop N Axial.width (Axial.conjugate K) M ∧
      A.ImplementsDisk s K ∧
      Represents l atTop Axial.width (P.bottom χ) (sample K) Q ∧
      Exterior.Represents l atTop (Axial.shifted N K (P.bottom χ)) (P.bottom χ) Q ∧
      Exterior.Near (Exterior.limits l atTop) (fun z => N z.2.2) Q (P.bottom χ) ∧
      Exterior.Far (Exterior.limits l atTop) (fun z => N z.2.2) Q ∧
      Tendsto (fun z : ℕ × ℕ × ι => (source (Q (Axial.far z.1,z.2))).real Set.univ)
        (atTop.curry (atTop.curry l)) (𝓝 1) := by
  obtain ⟨s,h₁,M,hm,K,hK,hJ,hc,hv⟩ := A.select hn hs (by rwa [he])
  obtain ⟨Q,hx,hy,h₃,h₄⟩ := Positive.pair (hK.preparation hd) hJ he 2 ht hd hm.le hn
    Axial.width_limit (.of_forall Axial.width_pos)
  exact ⟨s,h₁,M,hm,K,Q,hK,hJ,hv,hx,hy,h₃,h₄,Positive.mass hn hK hc hx hy⟩

theorem pair (hn : Tendsto N l atTop) (hs : SimpleBottom P χ)
    (he : P.bottom ψ = P.bottom χ) (hd : 0 ≤ P.bottom χ) (ht : Current.BoundedTwist) :
    ∃ s > (0:ℝ), ∃ M > (0:ℝ), ∃ (K : Family N Axial.width) (Q : ℝ × ℕ × ι → Wall.Pair),
      Point P χ l atTop N Axial.width (rescale s A.x) K M ∧
      Preparation P ψ l atTop N Axial.width (Axial.conjugate K) M ∧
      Represents l atTop Axial.width (P.bottom χ) (sample K) Q ∧
      Exterior.Represents l atTop (Axial.shifted N K (P.bottom χ)) (P.bottom χ) Q ∧
      Exterior.Near (Exterior.limits l atTop) (fun z => N z.2.2) Q (P.bottom χ) ∧
      Exterior.Far (Exterior.limits l atTop) (fun z => N z.2.2) Q ∧
      Tendsto (fun z : ℕ × ℕ × ι => (source (Q (Axial.far z.1,z.2))).real Set.univ)
        (atTop.curry (atTop.curry l)) (𝓝 1) := by
  obtain ⟨s,h₁,M,hm,K,Q,hK,hJ,_,hrest⟩ := A.coupled hn hs he hd ht
  exact ⟨s,h₁,M,hm,K,Q,hK,hJ,hrest⟩

end AdjointDisk
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
