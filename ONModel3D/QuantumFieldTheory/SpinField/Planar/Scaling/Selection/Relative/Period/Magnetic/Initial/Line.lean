module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tagged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Line
import Mathlib.Tactic.Abel

/-! Normalize the real trial by the actual scalar reading. The
background law contributes the empty diagram, and its marked
coefficient vanishes before the magnetic observation is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Critical
open Slot (Mass)
open Reference (Reader)
open Letter.Packet.Field (rebase)
open Meet.Restart.Tagged (reader)
open Recovery.Letter
open Speed.Depth.Chain.Lookup.Symmetry
open UniqueCFT.Report (Law)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ a s : ℝ}
    {η : Wide} {g : Layout F u q}
    {Y : A → Mass F u} {T P : Reader A} {p : Law A}

def background (F : Network.Flow.Frame κ) (u : ℝ) (η : Wide) (p : Law A) (b : A) : Mass F u :=
  p.mass b • Report.vacuum F u η

def mix (η : Wide) (p : Law A) (Y : A → Mass F u) (a s : ℝ) :=
  background F u η p + (s/a) • (Y - background F u η p)

theorem colors_background {mark : Fin 2 → A → ℝ} (hz : ∀ i, p.mean (mark i) = 0) :
    Report.colors mark (background F u η p) = 0 := by
  funext i
  rw [Report.colors_apply]
  simp only [background,smul_smul,← sum_smul,Pi.zero_apply]
  have he : ∑ b, mark i b * p.mass b = 0 := by
    simp_rw [mul_comm (mark i _)]
    exact hz i
  rw [he,zero_smul]

theorem Represents.mix (h : Represents g η d Y T) (hp : Interval.Affine T p a s P) :
    Represents g η d (Initial.mix η p Y a s) P := by
  constructor
  · simp only [Initial.mix,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,sum_add_distrib,
      ← smul_sum,sum_sub_distrib,h.total,background,← sum_smul,p.total,one_smul,sub_self,
      smul_zero,add_zero]
  intro μ L Z hz b
  have ht : MemLp (fun ω => (T.law ω).mass b) 2 μ.toMeasure := by
    refine MemLp.of_bound (T.measurable b).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg ((T.law ω).positive b).le]
    exact (T.law ω).le_one _
  have hi : Integrable (fun ω => (T.law ω).mass b * Z ω) μ.toMeasure :=
    ht.integrable_mul hz.moment
  have hj := (hz.moment.integrable (by norm_num)).const_mul (p.mass b)
  simp only [Initial.mix,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,background,map_add,
    map_smul,map_sub,_root_.smul_apply,_root_.add_apply,_root_.sub_apply,smul_eq_mul,
    hz.vacuum,h.pair μ L Z hz]
  have hd : Integrable (fun ω => (T.law ω).mass b * Z ω - p.mass b * Z ω) μ.toMeasure := hi.sub hj
  rw [← integral_const_mul,← integral_sub hi hj,← integral_const_mul,
    ← integral_add hj (hd.const_mul _)]
  exact integral_congr_ae (.of_forall fun ω => by
    dsimp only
    rw [hp,Interval.rowMass,add_mul,mul_assoc (s/a),sub_mul])

variable (R : Report.Replacement F u Δ σ) {mark : Fin 2 → A → ℝ}

def trial (η : Wide) (p : Law A) (Y : A → Mass F u)
    (hz : ∀ i, p.mean (mark i) = 0) (ha : 0 < a)
    (hy : R.scalar mark R.base Y = a) : Report.Trial (R.scalar mark R.base) a where
  base := Y
  direction := a⁻¹ • (Y - background F u η p)
  center := hy
  unit := by
    have hb : R.scalar mark R.base (background F u η p) = 0 := by
      rw [Report.Replacement.scalar,ContinuousLinearMap.comp_apply,colors_background hz,map_zero]
    rw [map_smul,map_sub,hy,hb,sub_zero,smul_eq_mul,inv_mul_cancel₀ ha.ne']

theorem trial_line (hz : ∀ i, p.mean (mark i) = 0) (ha : 0 < a)
    (hy : R.scalar mark R.base Y = a) (s : ℝ) :
    (trial R η p Y hz ha hy).line s = mix η p Y a s := by
  have he : (s-a)*a⁻¹ = s/a - 1 := by rw [sub_mul,mul_inv_cancel₀ ha.ne',div_eq_mul_inv]
  change Y + (s-a) • a⁻¹ • (Y - background F u η p) = _
  rw [smul_smul,he,sub_smul,one_smul,mix]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
