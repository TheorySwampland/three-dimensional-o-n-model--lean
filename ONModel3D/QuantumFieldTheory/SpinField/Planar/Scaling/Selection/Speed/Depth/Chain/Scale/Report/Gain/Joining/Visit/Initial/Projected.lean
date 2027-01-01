module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Reader

/-! Average the letters over the signed internal group without changing their representation on the given moving field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Metric Critical
open Flow.Slot (Local Mass point)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product)
open Packing (Points cube)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ : ℝ}
    {μ : FieldLaw 2} {Z : Field 2 → ℝ} {L : Table.Map (Local F u)}
    {g : Layout F u q} {η : Wide} {Y : A → Mass F u} {T : Reader A}

open Recovery.Letter.Restart.Symmetry (Signed Group3)
open Letter.Packet.Field.Symmetry (Covariant)
open Mark.Orbit (pull)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open Initial.Orbit (field reading component action action_apply project project_apply mean)

variable {ρ : Group3 →* Equiv.Perm A}

theorem External.turn (h : External g η d μ L Z) (hm : SignedLaw μ)
    (s : Signed (Fin 2)) :
    ∃ W, External g η d μ (Mark.Orbit.pull s L) W ∧
      ∀ f : Field 2 → ℝ, MemLp f 2 μ.toMeasure →
        (∫ ω, f ω * W ω ∂μ.toMeasure) = ∫ ω, f (field s ω) * Z ω ∂μ.toMeasure := by
  obtain ⟨W,hW,he⟩ := transport (hm.preserving s) h.moment
  refine ⟨W,⟨h.bounded,hW,?_⟩,he⟩
  intro k c f hf
  let t (i) := componentTest (N := 2) (c i) (f (c i))
  have hp (ω : Field 2) (i) := Initial.Orbit.component s ω (c i) (f (c i))
  rw [he _ (memLp_product h.bounded.products t)]
  simp_rw [Initial.Orbit.reading s g η d L c f]
  rw [integral_const_mul,h.pair _ _ (fun j => f (s.perm.symm j)) (fun _ => hf _),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only [Function.comp_apply,t]
  simp only [Equiv.symm_apply_apply]
  change _ = (∏ i, field s ω (componentTest (N := 2) (c i) (f (c i)))) * Z ω
  simp_rw [hp]
  rw [prod_mul_distrib,mul_assoc]

theorem Realized.projected (h : Realized g η d Y T μ)
    (hc : Covariant ρ T) (hm : SignedLaw μ) :
    Realized g η d (Initial.Orbit.project ρ Y) T μ := by
  have hr (s : Signed (Fin 2)) : Realized g η d (Initial.Orbit.action ρ s Y) T μ := by
    constructor
    · simp only [action_apply,← map_sum]
      rw [Equiv.sum_comp (ρ (1,s)) Y,h.total,Initial.Orbit.vacuum]
    intro L Z hz a
    obtain ⟨W,hw,he⟩ := hz.turn hm s⁻¹
    rw [action_apply,Mark.Orbit.eval_push,h.pair _ _ hw]
    refine (he _ (reader_square _ T (ρ (1,s) a))).trans ?_
    exact integral_congr_ae (.of_forall fun ω => congrArg (· * Z ω)
      (Initial.Orbit.covariant hc s a ω))
  constructor
  · rw [project_apply]
    simp only [Pi.smul_apply,Finset.sum_apply,← smul_sum]
    rw [sum_comm]
    simp_rw [fun s => (hr s).total]
    exact mean _
  intro L Z hz a
  rw [project_apply]
  simp only [Pi.smul_apply,Finset.sum_apply,map_smul,map_sum,_root_.smul_apply,_root_.sum_apply,
    fun s => (hr s).pair _ _ hz a]
  exact mean _

theorem Certified.projected (h : Certified g η d Y T)
    (hc : Covariant ρ T) (hm : SignedLaw μ) :
    Realized g η d (Initial.Orbit.project ρ Y) T μ :=
  Realized.projected h.realized hc hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
