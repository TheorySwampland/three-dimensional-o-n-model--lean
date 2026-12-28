module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signal

/-! A single positive normalization applies to the already selected
kernels and to their transposes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (SimpleBottom PositivePlane)
open Selection.Threshold (Fiber)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
  {C : ℝ → Frame P l} {χ ψ : P.Charge} {R : Requirement P l N}
  {A : Data C χ ψ R} {s M : ℝ} {K : Family N Axial.width}

def Retained (A : Data C χ ψ R) (s : ℝ) (K : Family N Axial.width) : Prop :=
  ∀ᶠ j in atTop, ∃ (J : Board.Patch N (Axial.width j)) (hs : 0 ≤ s),
    Chosen A j J ∧ ∀ i, K j i = (J i).scaled hs

theorem Retained.records (h : Retained A s K) (hn : Tendsto N l atTop) (hm : s ≤ M) :
    ∀ᶠ j in atTop,
      Board.Records l N (Axial.width j) (rescale s A.x) (K j) M ∧
      Board.Records l N (Axial.width j) (rescale s A.y) (Board.adj (K j)) M := by
  filter_upwards [h] with j hj
  obtain ⟨J,hs,⟨b,T,hx,hy,_,hf,_⟩,he⟩ := hj
  rw [show K j = fun i => (J i).scaled hs from funext he]
  exact ⟨(hf.records hn (Axial.width_pos j) hx).scaled hs hm,
    (hf.dual.records hn (Axial.width_pos j) hy).scaled hs hm⟩

theorem Retained.calibrated (h : Retained A s K) (hn : Tendsto N l atTop) :
    Axial.Calibrated l N (rescale s A.x) χ K A.D := by
  refine ⟨Disk.scale_of_terminal A.unit,?_⟩
  filter_upwards [h] with j hj m hm
  obtain ⟨J,hs,⟨b,T,hx,_,_,hf,_⟩,he⟩ := hj
  unfold sample
  rw [show K j = fun i => (J i).scaled hs from funext he]
  change Tendsto _ l (𝓝 (‖A.D (s • A.x.state (m+j))‖^2))
  rw [map_smul,norm_smul,Real.norm_of_nonneg hs,mul_pow]
  exact ((hf.axial hn hx m hm).const_mul _).congr fun i => (reflected_scaled (J i) hs _).symm

theorem Retained.grounded (h : Retained A s K) (hn : Tendsto N l atTop)
    (hp : Point P χ l atTop N Axial.width (rescale s A.x) K M) :
    Grounded (fun m => C ((2:ℝ)^m)) χ K := by
  refine Cross.grounded hn hp (h.calibrated hn) ?_
  filter_upwards [h] with j hj
  obtain ⟨J,hs,⟨b,T,_,_,hr,hf,_⟩,he⟩ := hj
  rw [show K j = fun i => (J i).scaled hs from funext he]
  exact (hr.reads.measures hn hf).scaled hs

theorem Retained.aligned (h : Retained A s K) : Aligned C (rescale s A.x) A.D K := by
  filter_upwards [h] with j hj m hm u hu
  obtain ⟨J,hs,⟨b,T,hx,_,hr,hf,_⟩,he⟩ := hj
  exact scaled hs hx hr.forward hf he m hm hu

theorem Retained.back (h : Retained A s K) :
    Aligned C (rescale s A.y) A.E (Axial.conjugate K) := by
  filter_upwards [h] with j hj m hm u hu
  obtain ⟨J,hs,⟨b,T,_,hy,hr,hf,_⟩,he⟩ := hj
  refine scaled hs hy hr.back hf.dual ?_ m hm hu
  intro i
  change transpose (K j i) = _
  rw [he]
  rfl

theorem Data.normalize [l.NeBot] (A : Data C χ ψ R) (hn : Tendsto N l atTop)
    (hs : SimpleBottom P χ) (hp : PositivePlane (C 1))
    (hg : ⟪A.x.state 0,P.ground χ⟫_ℝ ≠ 0) (hd : 0 ≤ P.bottom ψ) :
    ∃ s > (0:ℝ), ∃ M > (0:ℝ), ∃ K : Family N Axial.width,
      Point P χ l atTop N Axial.width (rescale s A.x) K M ∧
      Preparation P ψ l atTop N Axial.width (Axial.conjugate K) M ∧ Retained A s K := by
  obtain ⟨J,hJ⟩ := A.select hn
  obtain ⟨c,hc,he⟩ := choose hn hs A.direct A.unit (A.aligned hJ) hp hg
  have hi := inv_pos.mpr hc
  let K : Family N Axial.width := fun j i => (J j i).scaled hi.le
  have hr : Retained A c⁻¹ K :=
    hJ.mono fun j hj => ⟨J j,hi.le,hj,fun _ => rfl⟩
  let M := max c⁻¹ (max ‖(rescale c⁻¹ A.x).state 0‖ ‖(rescale c⁻¹ A.y).state 0‖)
  have hm : c⁻¹ ≤ M := le_max_left ..
  have hx : ‖(rescale c⁻¹ A.x).state 0‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hy : ‖(rescale c⁻¹ A.y).state 0‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have ht := hr.records hn hm
  have hb : P.project ψ ((rescale c⁻¹ A.y).state 0) = (rescale c⁻¹ A.y).state 0 := by
    change P.project ψ (c⁻¹ • A.y.state 0) = c⁻¹ • A.y.state 0
    rw [map_smul,A.back]
  refine ⟨c⁻¹,hi,M,hi.trans_le hm,K,⟨?_,?_,hx,ht.mono fun _ h => h.1⟩,
    ⟨?_,?_⟩,hr⟩
  · change P.project χ (c⁻¹ • A.x.state 0) = c⁻¹ • A.x.state 0
    rw [map_smul,A.direct]
  · change c⁻¹ • A.x.mode (P.bottom χ) = _
    rw [he,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  · exact ht.mono fun _ h => h.2.1.mono fun _ hu => hu.1
  · exact ht.mono fun _ h => h.2.expansion hb hd hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed
end
