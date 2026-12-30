module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Heat.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product

/-! The ordered slice and the cylinder norm estimate give convergence
of the real-time averaged products to every reconstructed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Critical.Interaction Filter MeasureTheory
open Critical.Vacuum (moment moment_make make)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (average average_self)
open scoped InnerProductSpace Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

def Wick.pulse {hm : RepresentsMoments Q M} {T : Probe.Traces hm} (h : Wick T C Ω B)
    (b : Probe.Letter) {c : ℝ} (hc : 0 < c) : H →L[ℂ] H :=
  average h.clock b.temporal_smooth.continuous b.temporal_compact (B (cut b hc))

theorem Wick.pulse_self {hm : RepresentsMoments Q M} {T : Probe.Traces hm} (h : Wick T C Ω B)
    (b : Probe.Letter) {c : ℝ} (hc : 0 < c) : IsSelfAdjoint (h.pulse b hc) :=
  average_self h.clock _ _ (h.self _)

variable {S : LatticeFamily} {η c R : ℝ}
    (hS : IsRawField S) (hg : Growth η c R) (hη : 0 < η) (hc : 0 < c)
    (hR : 0 < R) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable (hM : Reconstructs Q M W) {T : Probe.Traces hM.1}
    (h : Wick T C Ω B) (hd : cyclic C Ω B = ⊤)

include hS hQ h in
theorem Wick.ordered {k : ℕ} (b : Fin k → Probe.Letter) {z : ℕ → Fin k → ℝ}
    (hz : ∀ n i, 0 < z n i) (hu : ∀ i, Tendsto (fun n => z n i) atTop atTop) :
    Probe.OnOrdered C Ω (fun n i => B (cut (b i) (hz n i))) Q (fun i => (b i).color)
      (fun x => ∏ i, (b i).spatial (x i)) := by
  intro y hy
  have ht : StrictMono (fun i => y i 0) := fun i j hij => (hy i).2 j hij
  have hclip := clipped_moment hS hQ hM T b ht hz hu
  have ha := (Complex.continuous_ofReal.tendsto _).comp hclip
  rw [← spatial_integral_swap hS hQ (fun i => (b i).color) y
    (fun x => ∏ i, (b i).spatial (x i))]
  simp only [Probe.spatialAt,← Complex.ofReal_mul,integral_complex_ofReal]
  refine ha.congr fun n => ?_
  exact (h.amplitude (fun i => cut (b i) (hz n i)) hy).symm

include hS hg hη hc hR hQ hline h hd in
theorem Wick.word_limit {k : ℕ} (b : Fin k → Probe.Letter) {z : ℕ → Fin k → ℝ}
    (hz : ∀ n i, 0 < z n i) (hu : ∀ i, Tendsto (fun n => z n i) atTop atTop) :
    Tendsto (fun n => ⟪Ω,(List.ofFn (fun i => h.pulse (b i) (hz n i))).prod Ω⟫_ℂ)
      atTop (𝓝 (moment W (List.ofFn fun i => (b i).entry))) := by
  obtain ⟨A,hA⟩ := Wick.controlled hS hg hη hc hR hQ hline h hd b hz
  have ho := Wick.ordered hS hQ hM h b hz hu
  obtain ⟨hs,hsc,hsm⟩ := Transfer.separated_plane_test
    (fun i => (b i).spatial_smooth) (fun i => (b i).spatial_compact)
    (fun i => (b i).spatial_mass)
  obtain ⟨ht',htc⟩ := Transfer.separated_time_test (fun i => (b i).temporal_smooth)
    (fun i => (b i).temporal_compact)
  obtain ⟨hg,hgc,heq⟩ := Transfer.separated_smear_data (fun i => (b i).temporal_smooth)
    (fun i => (b i).spatial_smooth) (fun i => (b i).temporal_compact)
    (fun i => (b i).spatial_compact)
  let f (i) := JointField.complexify (b i).test
  have hw (X : Config 2 k) : SchwartzMap.productTensor f X = ((∏ i, (b i).test (X i) : ℝ) : ℂ) := by
    rw [SchwartzMap.productTensor_apply,Complex.ofReal_prod]
    rfl
  have hlim := ho.distribution h.clock hA hs.continuous hsc hsm ht'.continuous htc hg hgc heq hM hw
  change Tendsto _ _ (𝓝 (moment W (make (fun i => (b i).color) f)))
  rw [moment_make]
  refine hlim.congr fun n => ?_
  exact Transfer.realValue_average h.clock (fun i => B (cut (b i) (hz n i)))
    (fun i => (b i).temporal_smooth.continuous) (fun i => (b i).temporal_compact)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
