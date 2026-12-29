module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Insertion

/-! An ordered vacuum moment is a continuous linear functional in any single test slot. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical.Vacuum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

variable {d : ℕ} {Label : Type*}

private theorem pairing_reverse (W : JointDistribution d Label) (u v : Word d Label) :
    pairing W (reverseAdjoint u) v = moment W (u ++ v) := by
  rw [pairing,reverseAdjoint_reverseAdjoint]

/-- Freeze the labels, prefix, and suffix, leaving a single test variable. -/
def momentSlot (W : JointDistribution d Label) (u v : Word d Label) (a : Label) :
    Window d →L[ℂ] ℂ where
  toFun f := moment W (u ++ (a,f) :: v)
  map_add' f g := by
    simpa only [pairing_reverse] using pairing_prepend_add W a (reverseAdjoint u) v f g
  map_smul' c f := by
    simpa only [pairing_reverse,RingHom.id_apply,smul_eq_mul] using
      pairing_prepend_smul W a (reverseAdjoint u) v c f
  cont := by
    let L := Fin.append (labels (reverseAdjoint u) ∘ Fin.rev) (Fin.cons a (labels v))
    let T (f : Window d) := Fin.append (reverseTests (tests (reverseAdjoint u))) (Fin.cons f (tests v))
    have hT : Continuous T := (Fin.continuous_append _ _).comp (continuous_const.prodMk (continuous_insertTests _))
    refine ((W _ L).continuous.comp (SchwartzMap.productTensor_continuous.comp hT)).congr fun f => ?_
    change W _ L (SchwartzMap.productTensor (T f)) = _
    rw [← pairing_prepend W a f (reverseAdjoint u) v,pairing_reverse]

theorem momentSlot_apply (W : JointDistribution d Label) (u v : Word d Label)
    (a : Label) (f : Window d) :
    momentSlot W u v a f = moment W (u ++ (a,f) :: v) := by
  unfold momentSlot
  rfl

/-- The difference of the two ordered words when a test in the middle of the first word varies. -/
def exchangeSlot (W : JointDistribution d Label) (δ : ℂ) (u v : Word d Label)
    (a : Label) (b : JointField.Letter d Label) : Window d →L[ℂ] ℂ :=
  δ • momentSlot W u (v ++ [b]) a - conj δ • momentSlot W (b :: u) v a

theorem exchangeSlot_apply (W : JointDistribution d Label) (δ : ℂ) (u v : Word d Label)
    (a : Label) (b : JointField.Letter d Label) (f : Window d) :
    exchangeSlot W δ u v a b f =
      δ * moment W ((u ++ (a,f) :: v) ++ [b]) - conj δ * moment W (b :: (u ++ (a,f) :: v)) := by
  simp only [exchangeSlot,sub_apply,smul_apply,smul_eq_mul,
    momentSlot_apply,List.append_assoc,List.cons_append]

/-- The same ordered difference as a functional of the exterior test. -/
def exchangeExterior (W : JointDistribution d Label) (δ : ℂ) (u : Word d Label) (a : Label) :
    Window d →L[ℂ] ℂ :=
  δ • momentSlot W u [] a - conj δ • momentSlot W [] u a

theorem exchangeExterior_apply (W : JointDistribution d Label) (δ : ℂ) (u : Word d Label)
    (a : Label) (f : Window d) :
    exchangeExterior W δ u a f =
      δ * moment W (u ++ [(a,f)]) - conj δ * moment W ((a,f) :: u) := by
  simp only [exchangeExterior,sub_apply,smul_apply,smul_eq_mul,momentSlot_apply,List.nil_append]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
