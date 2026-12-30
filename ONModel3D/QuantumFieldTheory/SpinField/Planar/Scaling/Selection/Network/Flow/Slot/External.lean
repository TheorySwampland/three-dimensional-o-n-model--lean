module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Forward

/-! External pairings of the local replacement, in the stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ Filter
open scoped Topology

namespace Room

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Placement F u) (o : F.Tables)
local notation "Z" => (ι → ℝ)
local notation "V" => (κ → ℝ)
local notation "W" => Mass F u
local notation "X" => Table.Map F.Tone

variable [DecidableEq ι] (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (x : (ι → ℝ) → Table.Map F.Tone) (I : (ι → ℝ) → Mass F u) (O : (ι → ℝ) → Mass F u →L[ℝ] ℝ)
local notation "J" => Separated.Quotient D M

theorem source_nonpos (n : ℤ) (hn : n ≤ 0) :
    Grid.rows D M (h.display p o x I O).source n = 0 := by
  funext i
  have he (z) : (h.display p o x I O).source z n = 0 := by
    change Line.move 0 (outer h.fit.one h.upper η o (x z)) (h.positive (Line.atom (I z))) n = _
    rw [Line.move_apply,sub_zero,h.causal.before _ hn,map_zero]
  simp only [Grid.rows,Grid.vector,he,Pi.zero_apply,sample_const,zero_smul]

theorem direct_negative (n : ℤ) (hn : n < 0) :
    Grid.scalar D M (h.display p o x I O).direct n = 0 := by
  have he (z) : (h.display p o x I O).direct z n = 0 := by
    change Line.move 0 (O z) ((1 + h.positive) (Line.atom (I z))) n = _
    rw [Line.move_apply,sub_zero,_root_.add_apply]
    change O z (Line.atom (I z) n + h.positive (Line.atom (I z)) n) = _
    rw [h.causal.before _ hn.le,add_zero,Line.atom_apply,ite_eq_right hn.ne,map_zero]
  simp only [Grid.scalar,he,sample_const,zero_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem observed (n : ℕ) (z : Z) :
    (h.display p o x I O).solution z n = γ^n * O z (h.residual p o n (x z) (I z)) := by
  rw [display_solution,Line.move_apply,sub_zero,residual,extract_apply,map_smul,smul_eq_mul,
    inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ h.radius.ne')]

variable {p o x I O D M} {a : (ι → ℝ) → ℝ} {w : ℕ → κ → Separated.Quotient D M}
    {b : κ → Separated.Quotient D M} {v : ℕ → Separated.Quotient D M} {q : Separated.Quotient D M}

theorem pairing_split (hu : IsUnit (denominator F γ (ladders o η (F.slice o η.width))))
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hi : AnalyticAt ℝ I 0) (ho : AnalyticAt ℝ O 0)
    (ha : AnalyticAt ℝ a 0) (hg : 1 < a 0)
    (he : (h.display p o x I O).Forward D M a w b v q) (n : ℕ) :
    v n = (sample D M a)^n * q +
      sample D M (fun z => γ^n * O z (h.residual p o n (x z) (I z))) := by
  have hr := h.regular p o hu hx hx₀ hi ho
  rw [he.split (h.source_nonpos p o D M x I O) (h.direct_negative p o D M x I O) hr ha hg]
  simp only [Grid.scalar,observed]

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
