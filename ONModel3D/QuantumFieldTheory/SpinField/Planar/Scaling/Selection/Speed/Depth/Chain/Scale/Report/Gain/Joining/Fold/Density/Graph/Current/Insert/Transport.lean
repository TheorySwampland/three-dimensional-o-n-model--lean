module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Chart
import Mathlib.Tactic.Linarith

/-! A chart receives a normalized signed source through a measurable choice of row. The source discount is chosen after bounding the time by the geometric cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Hulled)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q] {F : Frame κ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {q : Family ℕ X (Table.Map F.Tone)} {d : P → ℝ}
    {K H : Table.Map F.Tone → P → ℝ} {T U : ℕ → ℕ → X → P → Direction}

variable {g : Q → ℤ} {u : Q → ℝ}
    {L : Table.Map F.Tone → Q → ℝ} {R : ℕ → ℕ → X → Q → Direction}
    {D ε : ℝ}

theorem discount (hε : 0 < ε) (hD : 0 < D) {b : ℝ} {j : ℤ} (h : |(j:ℝ)| ≤ D*b) :
    |exp (-(ε*b)) / (exp (-(ε/D))) ^ j.natAbs| ≤ 1 := by
  have hp := pow_pos (Real.exp_pos (-(ε/D))) j.natAbs
  rw [abs_of_pos (div_pos (Real.exp_pos _) hp),div_le_iff₀ hp,one_mul,← Real.exp_natCast_mul,
    Real.exp_le_exp,Nat.cast_natAbs,Int.cast_abs,mul_neg,neg_le_neg_iff]
  calc
    _ ≤ (D*b) * (ε/D) := mul_le_mul_of_nonneg_right h (div_pos hε hD).le
    _ = ε*b := by rw [mul_comm D,mul_assoc,mul_div_cancel₀ _ hD.ne',mul_comm]

theorem transport (h : Line.Source l w v q g u L R)
    (hw : PositiveScale l w) (f : P → Q) (hf : Measurable f)
    (hd : Measurable d) (hg : Measurable g) (hD : 0 < D)
    (hb : ∀ b, |(g (f b):ℝ)| ≤ D*d b) :
    Chart l w v q d (fun z b => u (f b) * L z (f b))
      (fun s n x b => PowerSeries.C (u (f b)) * R s n x (f b)) := by
  intro ε hε
  let ξ := exp (-(ε/D))
  have hξ : ξ ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hε hD))⟩
  let m := fun b => exp (-(ε*d b)) / ξ ^ (g (f b)).natAbs
  have hm : Measurable m := (measurable_const.mul hd).neg.exp.div
    ((measurable_of_countable (fun j : ℤ => ξ^j.natAbs)).comp (hg.comp hf))
  let M := Flow.pullback f hf m hm zero_le_one fun b => discount hε hD (hb b)
  have hM (T : Table.Map Q) (b) : M T b = m b * T (f b) := rfl
  have he (b : P) (x : ℝ) :
      m b * (ξ ^ (g (f b)).natAbs * u (f b) * x) = exp (-(ε * d b)) * (u (f b) * x) := by
    unfold m
    rw [mul_assoc (ξ ^ _),← mul_assoc,div_mul_cancel₀ _ (pow_pos hξ.1 _).ne']
  obtain ⟨A,Z,W,hA,hZ,ha,hW,hr⟩ := h hξ
  refine ⟨_,_,_,bounded_linear M hA,Line.linear M hZ,read_modulo M hw ha,?_,fun B => ?_⟩
  · intro z b
    rw [hM,hW,he]
  filter_upwards [hr (D*B)] with s hs n i hi x b hx
  have ht : |(g (f b) : ℝ)| ≤ D*B*window w s := by
    rw [mul_assoc]
    exact (hb b).trans (mul_le_mul_of_nonneg_left hx hD.le)
  change M (A s i (fun _ => x)) b = _
  rw [hM]
  refine (congrArg (m b * ·) (hs n i hi x _ ht)).trans ?_
  rw [he,PowerSeries.coeff_C_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
