module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Relative

/-! Continuity on the whole finite product, without truncating any
center or any record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)

theorem continuous_bound (β : ℝ) (m : ℕ) : Continuous (bound (m := m) β) := by
  have h (i : Arm) : Continuous fun x : Sample m => Polar.last (x.2 i) :=
    Polar.continuous_last.comp ((continuous_apply i).comp continuous_snd)
  unfold bound
  fun_prop

theorem continuous_read (m : ℕ) : Continuous (read (m := m) (N := N) (V := V) e) :=
  (continuous_pi fun _ => (continuous_apply _).comp continuous_fst.snd).prodMk
    (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

theorem continuous_coupling (a : ℝ) (m : ℕ) (i : Arm) :
    Continuous (fun p : Sample m × Spin N => coupling G a p.1 i p.2) := by
  have h : Continuous (fun p : Sample m × Spin N => Polar.last (p.1.2 i)) :=
    Polar.continuous_last.comp ((continuous_apply _).comp continuous_fst.snd)
  have hg := continuous_spin G i.2
  unfold coupling Normal.dot
  fun_prop

theorem continuous_tip_joint (s a : ℝ) (L : Arm → ℝ) (m : ℕ) (i : Arm) :
    Continuous (fun p : Sample m × Spin N => tip G s a L p.1 i p.2) := by
  have h := continuous_coupling G a m i
  have hg := continuous_spin G i.2
  unfold tip
  fun_prop

theorem continuous_side_joint (s a : ℝ) (L : Arm → ℝ) (m : ℕ) (o : Bool) :
    Continuous (fun p : Sample m × Spin N => side G s a L p.1 o p.2) :=
  continuous_finsetProd _ fun _ _ => continuous_tip_joint G _ _ _ _ _

theorem continuous_strip (a : ℝ) : Continuous (strip G e a) :=
  ((continuous_const.mul (Trace.continuous_bond _ _ _ _ _)).cexp).mul
    (continuous_const.mul (Trace.continuous_bond _ _ _ _ _)).cexp

theorem continuous_packet (s a : ℝ) (L : Arm → ℝ) (m : ℕ) :
    Continuous (fun p : (V → Spin N) × Sample m => packet G e s a L p.2 p.1) :=
  (((continuous_side_joint G s a L m true).comp
    (continuous_snd.prodMk ((continuous_apply (G.u e)).comp continuous_fst))).mul
    ((continuous_side_joint G s a L m false).comp
      (continuous_snd.prodMk ((continuous_apply (G.v e)).comp continuous_fst)))).mul
    ((continuous_strip G e 0).comp continuous_fst)

theorem continuous_change (s : ℝ) (m : ℕ) :
    Continuous (fun p : (V → Spin N) × Sample m => change G e s p.2 p.1) := by
  have h := Complex.continuous_re.comp (continuous_packet G e s 0 1 m)
  simpa only [Function.comp_def, packet_zero, Complex.ofReal_re] using h

theorem continuous_extra (t : E → ℝ) (L : Arm → ℝ) (m : ℕ) :
    Continuous (extra (m := m) G t e L) :=
  continuous_finsetProd _ fun i _ => (continuous_const.mul
    ((continuous_coupling G (t e) m i).comp ((continuous_read e m).prodMk
      ((continuous_apply (Leaf.corner G.u G.v (e,i.1))).comp continuous_fst.fst)))).cexp

theorem continuous_original (a : ℝ) : Continuous (original G e a) := by
  have h₁ := G.continuous_A (G.u e) true
  have h₂ := G.continuous_A (G.v e) true
  unfold original ratio first second Normal.dot
  fun_prop

variable [Fintype E]

theorem continuous_bias (t : E → ℝ) : Continuous (Tilted.bias G t) := by
  rw [show Tilted.bias G t = fun σ => ∏ i, original G i (t i) σ from
    (funext (original_prod G t)).symm]
  exact continuous_finsetProd _ fun i _ => continuous_original _ _ _

theorem continuous_weight (t : E → ℝ) (L : Arm → ℝ) (m : ℕ) :
    Continuous (weight (m := m) G t e L) :=
  (Endpoint.continuous_boost G m t).mul (continuous_extra G e t L m)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
