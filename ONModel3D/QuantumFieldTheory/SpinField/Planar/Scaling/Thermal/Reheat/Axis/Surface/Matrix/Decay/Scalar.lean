module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Window
public import UniqueCFT.Conformal.Notch.Reserve
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Irreducible
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Window
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! Distant disks with vanishing joint information make every global
commuting unitary scalar. The two patches are read on one common mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter Set Metric UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open Light Light.Ultra Light.Recover
open Lower.Splitting (commutant_le_open)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {G : Ground H} {b : ℕ → Length.Band}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}

private theorem irreducible_of_localized {V : Ultrafilter Index} {l : Filter ℕ}
    (hΩ : ‖Ω‖ = 1) (hc : Cyclic (planeNet N univ) Ω) (ho : Notch.Outer (planeNet N))
    (hV : (V : Filter Index) ≤ mesh l)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (A B : Set ℂ) (P Q : Light.Patch) (W : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer),
      IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧
      (∀ᶠ i : Index in V, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Equator.Plane.layer i.2.1) ∧
      W Ω = vector V (state b) ∧ Localized V W P (planeNet N A) ∧
      Localized V W (P.remove Q) (planeNet N B) ∧ Decay.CovBound b V P Q ε) :
    ∀ a ∈ (planeNet N univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  let D := (planeNet N univ).commutant
  have hunitary (a : H →L[ℂ] H) (ha : a ∈ D) (hu : a ∈ unitary (H →L[ℂ] H)) :
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
    apply Lower.Splitting.scalar_of_variance hΩ hc ha
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    by_contra! hpos
    obtain ⟨A,B,P,Q,W,hAo,hAn,hBo,hBn,hFit,hW,hA,hB,hsmall⟩ := h _ (half_pos hpos)
    exact (Decay.variance_le hFit hV hW hA hB (commutant_le_open ho hAo hAn ha)
      (commutant_le_open ho hBo hBn ha) hu hsmall).not_gt (half_lt_self hpos)
  let S := Submodule.span ℂ ({1} : Set (H →L[ℂ] H))
  have hclosed : IsClosed (D.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra,← D.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  let localAlgebra := StarSubalgebra.cstarAlgebra D.toStarSubalgebra (h_closed := hclosed)
  have hspan : Submodule.span ℂ (unitary D.toStarSubalgebra : Set D.toStarSubalgebra) ≤
      S.comap D.toStarSubalgebra.subtype.toLinearMap := by
    apply Submodule.span_le.mpr
    intro a ha
    obtain ⟨c,hc'⟩ := hunitary a a.property (Unitary.map_mem D.toStarSubalgebra.subtype ha)
    exact Submodule.mem_span_singleton.mpr ⟨c,hc'.symm⟩
  intro a ha
  have hmem : (⟨a,ha⟩ : D.toStarSubalgebra) ∈
      Submodule.span ℂ (unitary D.toStarSubalgebra : Set D.toStarSubalgebra) := by
    rw [@CStarAlgebra.span_unitary (↥D.toStarSubalgebra) localAlgebra]
    trivial
  obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp (show a ∈ S from hspan hmem)
  exact ⟨c,hc'.symm⟩

theorem FittedLocalization.irreducible (h : FittedLocalization b G.vacuum (planeNet G.net) t V)
    (hV : (V : Filter Index) ≤ Light.mesh U)
    (hd : Decay.Distant b t U) (ho : Notch.Outer (planeNet G.net)) :
    ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  let ω : ℕ → Circle × ℂ := fun _ => (1,0)
  have hω : ∀ i, (ω i).2 ∈ cell := by simp [ω,mem_cell]
  obtain ⟨W,hW,hlocal⟩ := h ω hω
  apply irreducible_of_localized (b := b) h.unit
    (Notch.plane_cyclic G univ isOpen_univ univ_nonempty) ho hV
  intro ε hε
  obtain ⟨L,hL,hinfo⟩ := hd ((ε/4)^2/54) (by positivity)
  obtain ⟨hFit,hRemove,hbound⟩ := Decay.window_of_record hV hL hε hinfo
  let A := ball (0 : ℂ) (1/2)
  let B := ball (L : ℂ) (1/2)
  let P := Lower.Contact.test t ω (ball (0 : ℂ) 1)
  let Q := Lower.Contact.test t ω (ball (L : ℂ) 1)
  have hBits : ∀ᶠ p : Index in V, P.bits p ∪ (P.remove Q).bits p ⊆ Light.Patch.total p :=
    hFit.mono fun _ hp => P.fits Q hp
  have hr : 0 < (1/2 : ℝ) := by norm_num
  refine ⟨A,B,P,Q,W,isOpen_ball,nonempty_ball.mpr hr,isOpen_ball,nonempty_ball.mpr hr,
    hFit,hW,?_,?_,hbound⟩
  · exact hlocal isOpen_ball (window_ball _ _) P
      (hBits.mono fun _ hp => Finset.subset_union_left.trans hp) (Lower.Splitting.half_margin hV 0)
  · obtain ⟨δ,hδ,hmargin⟩ := Lower.Splitting.half_margin (t := t) (ω := ω) hV (L : ℂ)
    refine hlocal isOpen_ball (window_ball _ _) (P.remove Q)
      (hBits.mono fun _ hp => Finset.subset_union_right.trans hp) ⟨δ,hδ,?_⟩
    filter_upwards [hmargin,hRemove] with p hp he a ha b hb
    rw [he]
    exact hp a ha b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
