module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signal

/-! Simultaneous selection of the normalized pair with additional
tests on the same signed operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology
open Selection.Threshold (Fiber)
open Mixing (SimpleBottom)
open Delete

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ ψ : P.Charge}
  (A : AdjointDisk P χ ψ l N) {R : Requirement P l N}
  {C : ℕ → Frame P l} {K : Family N Axial.width} {s M : ℝ}

theorem select (hn : Tendsto N l atTop) (hs : SimpleBottom P χ) (hd : 0 ≤ P.bottom ψ)
    (hr : Holds A R) :
    ∃ s > (0:ℝ), ∃ M > (0:ℝ), ∃ K : Family N Axial.width,
      Point P χ l atTop N Axial.width (rescale s A.x) K M ∧
      Preparation P ψ l atTop N Axial.width (Axial.conjugate K) M ∧
      Axial.Calibrated l N (rescale s A.x) χ K A.D ∧ A.ImplementsDisk s K ∧
      ∀ᶠ j in atTop, Selected A R s j (K j) := by
  obtain ⟨s,hi,_,_,_,hp,_⟩ := A.select hn hs hd
  let M := max s (max ‖(rescale s A.x).state 0‖ ‖(rescale s A.y).state 0‖)
  have hm : s ≤ M := le_max_left ..
  obtain ⟨K,hK⟩ := rows A hn hi.le hm hr
  have hg : P.project ψ ((rescale s A.y).state 0) = (rescale s A.y).state 0 := by
    change P.project ψ (s • A.y.state 0) = s • A.y.state 0
    rw [map_smul,A.back]
  have hj := hK.mono (fun _ h => h.1)
  refine ⟨s,hi,M,hi.trans_le hm,K,
    ⟨hp.charge,hp.bottom,(le_max_left _ _).trans (le_max_right _ _),hj.mono fun _ h => h.1⟩,
    ⟨?_,?_⟩,⟨A.scale,hj.mono fun _ h => h.2.2.2⟩,
    hj.mono fun _ h => h.2.2.1,hK.mono fun _ h => h.2⟩
  · exact hj.mono fun _ h => h.2.1.1.mono fun _ hi => hi.1
  · exact hj.mono fun _ h => h.2.1.expansion hg hd ((le_max_right _ _).trans (le_max_right _ _))

theorem ground (hn : Tendsto N l atTop)
    (hp : Point P χ l atTop N Axial.width (rescale s A.x) K M)
    (hc : Axial.Calibrated l N (rescale s A.x) χ K A.D)
    (hk : ∀ᶠ j in atTop, Selected A R s j (K j))
    (ht : ∀ j b E, R j b E → Reads C χ A.x A.D j b) : Grounded C χ K := by
  refine grounded hn hp hc ?_
  filter_upwards [hk] with j hj
  obtain ⟨b,E,J,T,hs,_,_,hR,he,hT,_⟩ := hj
  rw [show K j = fun i => (J i).scaled hs from funext he]
  exact ((ht j b E hR).measures hn hT).scaled hs

theorem coupled (hn : Tendsto N l atTop) (hs : SimpleBottom P χ)
    (he : P.bottom ψ = P.bottom χ) (hd : 0 ≤ P.bottom χ) (ht : Current.BoundedTwist)
    (hr : Holds A R) (hw : ∀ j b E, R j b E → Reads C χ A.x A.D j b) :
    ∃ s > (0:ℝ), ∃ M > (0:ℝ), ∃ (K : Family N Axial.width) (Q : ℝ × ℕ × ι → Wall.Pair),
      Point P χ l atTop N Axial.width (rescale s A.x) K M ∧
      Preparation P ψ l atTop N Axial.width (Axial.conjugate K) M ∧
      A.ImplementsDisk s K ∧ (∀ᶠ j in atTop, Selected A R s j (K j)) ∧ Grounded C χ K ∧
      Represents l atTop Axial.width (P.bottom χ) (sample K) Q ∧
      Exterior.Represents l atTop (Axial.shifted N K (P.bottom χ)) (P.bottom χ) Q ∧
      Exterior.Near (Exterior.limits l atTop) (fun z => N z.2.2) Q (P.bottom χ) ∧
      Exterior.Far (Exterior.limits l atTop) (fun z => N z.2.2) Q ∧
      Tendsto (fun z : ℕ × ℕ × ι => (source (Q (Axial.far z.1,z.2))).real Set.univ)
        (atTop.curry (atTop.curry l)) (𝓝 1) := by
  obtain ⟨s,h₁,M,hm,K,hK,hJ,hc,hv,hR⟩ := select A hn hs (by rwa [he]) hr
  obtain ⟨Q,hx,hy,h₃,h₄⟩ := Positive.pair (hK.preparation hd) hJ he 2 ht hd hm.le hn
    Axial.width_limit (.of_forall Axial.width_pos)
  exact ⟨s,h₁,M,hm,K,Q,hK,hJ,hv,hR,ground A hn hK hc hR hw,hx,hy,h₃,h₄,
    Positive.mass hn hK hc hx hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
