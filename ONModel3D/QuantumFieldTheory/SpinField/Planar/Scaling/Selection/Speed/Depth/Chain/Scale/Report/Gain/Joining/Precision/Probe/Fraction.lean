module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Measure

/-! Choose the annular layout after the compact probe, without changing the field or channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
open Network Network.Flow
open Letter.Period.Magnetic.Initial (Layout Polynomial channels)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Packet.Sensor (D)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Bump (mesh)
open Visit (radius)
variable {κ : Type} {F : Frame κ} {m M N n : ℕ} (d : ℝ)

variable (f : Window (outside M))

theorem narrow (hA : 1 ≤ F.protect) {e : ℝ} (he : 0 < e) :
    ∃ g : Layout F (3/8) (1/4), F.protect * g.fraction ≤ e := by
  let a := min e (1/16)
  have ha : 0 < a := lt_min he (by norm_num)
  have hp := zero_lt_one.trans_le hA
  refine ⟨⟨hA,by norm_num,by norm_num,a/F.protect,div_pos ha hp,?_,?_⟩,?_⟩
  · rw [mul_div_cancel₀ _ hp.ne']
    exact (min_le_right ..).trans (by norm_num)
  · rw [mul_div_cancel₀ _ hp.ne']
    linarith only [show a ≤ 1/16 from min_le_right ..]
  change F.protect * (a/F.protect) ≤ e
  rw [mul_div_cancel₀ _ hp.ne']
  exact min_le_left ..

theorem localize (G : Grading F m) (hA : 1 ≤ F.protect) (hm : 0 < m) (ℓ : ℕ) :
    ∃ N, M < N ∧ (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val ∧
      (∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p) ∧
      Visit.radius M N ≤ 3/8 ∧ ∃ g : Layout F (3/8) (1/4),
        ∀ j, ∀ x ∈ tsupport ⇑(channel d N f.val j),
          Visit.radius M N + F.protect * g.fraction ≤ ‖x‖ ∧ ‖x‖ ≤ 1/4 := by
  obtain ⟨L,hM,e,he,hf⟩ := limits f
  obtain ⟨N,hN,hd,hp⟩ := Visit.fit G ℓ hm (2*L+1)
  let δ := (Recovery.Letter.Bump.mesh N).val
  have hδ : 0 < δ := (Recovery.Letter.Bump.mesh N).property
  obtain ⟨g,hg⟩ := narrow hA (mul_pos hδ he)
  refine ⟨N,by omega,hd,hp,(small M (by omega)).le.trans (by norm_num),g,?_⟩
  intro j x hx
  obtain ⟨y,hy,h⟩ := trace d f N j hx
  rw [h]
  have h₀ := mul_le_mul_of_nonneg_left (hf y hy).1 hδ.le
  rw [mul_add] at h₀
  refine ⟨(add_le_add le_rfl hg).trans h₀,?_⟩
  exact (mul_le_mul_of_nonneg_left ((hf y hy).2.trans
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/2))) hδ.le).trans (small L hN).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
