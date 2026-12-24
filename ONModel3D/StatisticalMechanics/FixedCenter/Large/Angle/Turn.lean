module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition

/-! Rotations of the spin plane at every site,
uniform-phase-diagram/center/angle.md, lines 55–59. The rotation multiplies
the complex coordinate of the plane and keeps the other coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N}

def turnSpin (h : i ≠ j) (z : Circle) (s : Spin N) : Spin N :=
  ⟨assemble i j (transverse i j s.val) (z.val * planar i j s.val), by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      assemble_norm_sq h, norm_mul, Circle.norm_coe, one_mul, ← planar_norm_sq h,
      norm_eq_of_mem_sphere]⟩

@[simp] theorem planar_turnSpin (h : i ≠ j) (z : Circle) (s : Spin N) :
    planar i j (turnSpin h z s).val = z.val * planar i j s.val := planar_assemble h _ _

@[simp] theorem transverse_turnSpin (h : i ≠ j) (z : Circle) (s : Spin N) :
    transverse i j (turnSpin h z s).val = transverse i j s.val := transverse_assemble _ _ _ _

theorem spin_ext {s t : Spin N} (ht : transverse i j s.val = transverse i j t.val)
    (hp : planar i j s.val = planar i j t.val) : s = t := by
  apply Subtype.ext
  rw [← assemble_transverse_planar i j s.val, ht, hp, assemble_transverse_planar]

theorem turnSpin_mul (h : i ≠ j) (y z : Circle) (s : Spin N) :
    turnSpin h y (turnSpin h z s) = turnSpin h (y * z) s := by
  apply spin_ext (i := i) (j := j)
  · simp only [transverse_turnSpin]
  · simp only [planar_turnSpin, Circle.coe_mul, mul_assoc]

@[simp] theorem turnSpin_one (h : i ≠ j) (s : Spin N) : turnSpin h 1 s = s := by
  apply spin_ext (i := i) (j := j) <;> simp

theorem continuous_planar (i j : Fin N) : Continuous (fun s : Spin N => planar i j s.val) := by
  unfold planar
  fun_prop

theorem continuous_turnSpin (h : i ≠ j) :
    Continuous (fun p : Circle × Spin N => turnSpin h p.1 p.2) := by
  apply Continuous.subtype_mk
  refine (continuous_assemble h).comp (Continuous.prodMk ?_ ?_)
  · exact continuous_subtypeVal.comp ((continuous_spinProj i j).comp continuous_snd)
  · exact (continuous_subtypeVal.comp continuous_fst).mul
      ((continuous_planar i j).comp continuous_snd)

theorem turnSpin_joinSpin (h : i ≠ j) (z : Circle) (p : Disc i j × Circle) :
    turnSpin h z (joinSpin h p) = joinSpin h (p.1, z * p.2) := by
  apply spin_ext (i := i) (j := j)
  · rw [transverse_turnSpin]
    exact (transverse_assemble _ _ _ _).trans (transverse_assemble _ _ _ _).symm
  · rw [planar_turnSpin]
    simp only [joinSpin, planar_assemble h, Circle.coe_mul]
    ring

theorem turnSpin_preserving (h : i ≠ j) (z : Circle) :
    MeasurePreserving (turnSpin h z) (sphereLaw N) (sphereLaw N) := by
  have hc : Continuous (turnSpin (N := N) h z) :=
    (continuous_turnSpin h).comp (continuous_const.prodMk continuous_id)
  have hp := joinSpin_preserving h
  have hz : MeasurePreserving (fun p : Disc i j × Circle => (p.1, z * p.2))
      ((discLaw i j).prod XY.uniform) ((discLaw i j).prod XY.uniform) :=
    (MeasurePreserving.id _).prod (measurePreserving_mul_left _ z)
  refine ⟨hc.measurable, ?_⟩
  conv_lhs => rw [← hp.map_eq]
  rw [Measure.map_map hc.measurable hp.measurable]
  have he : turnSpin h z ∘ joinSpin h = joinSpin h ∘ fun p => (p.1, z * p.2) :=
    funext (turnSpin_joinSpin h z)
  rw [he]
  exact (hp.comp hz).map_eq

theorem contact_eq (i j : Fin N) (s t : Spin N) :
    contact i j s t = (planar i j s.val * conj (planar i j t.val)).re := by
  simp [contact, planar]

theorem wedge_eq (i j : Fin N) (s t : Spin N) :
    wedge i j s t = (conj (planar i j s.val) * planar i j t.val).im := by
  simp [wedge, planar]
  ring

variable {I : Type*}

/-- Independent plane rotations at the sites. -/
def turn (h : i ≠ j) (z : I → Circle) (σ : I → Spin N) : I → Spin N :=
  fun x => turnSpin h (z x) (σ x)

theorem turn_mul (h : i ≠ j) (y z : I → Circle) (σ : I → Spin N) :
    turn h y (turn h z σ) = turn h (y * z) σ := funext fun _ => turnSpin_mul h _ _ _

@[simp] theorem turn_one (h : i ≠ j) (σ : I → Spin N) : turn h 1 σ = σ :=
  funext fun _ => turnSpin_one h _

theorem continuous_turn (h : i ≠ j) :
    Continuous (fun p : (I → Circle) × (I → Spin N) => turn h p.1 p.2) :=
  continuous_pi fun x => (continuous_turnSpin h).comp
    (f := fun p : (I → Circle) × (I → Spin N) => (p.1 x, p.2 x))
    (((continuous_apply x).comp continuous_fst).prodMk ((continuous_apply x).comp continuous_snd))

theorem turn_preserving [Fintype I] (h : i ≠ j) (z : I → Circle) :
    MeasurePreserving (turn (N := N) h z) (prior I N) (prior I N) :=
  measurePreserving_pi _ _ fun x => turnSpin_preserving h (z x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
