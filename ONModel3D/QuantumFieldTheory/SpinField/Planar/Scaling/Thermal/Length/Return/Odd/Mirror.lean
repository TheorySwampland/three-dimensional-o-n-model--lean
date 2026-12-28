module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.MirrorBound

/-! The exterior square is bounded before testing a signed
inner combination. The threshold for a fixed wall is independent
of the number and placement of the inner words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Filter NonGaussian Collision Collision.Replica
open Collision.Replica.Free (Legs)
open Collision.Ring (Gauge PairedAt Zone fields exterior exteriorCostAt scaled gram Wall side inside)
variable {K : Type} [Fintype K] [LinearOrder K] {ν : Path} {z : UnitFn}
  {Γ : Gauge} {C M T η δ : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {w : Wall}

theorem exterior_le (hp : PairedAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      |exterior (ν n) z n w.axis (w.height n) (fields D z n t) s P N| ≤
        exteriorCostAt T Γ δ (P.length + N.length) := by
  filter_upwards [ordered hp.toPlanAt h hc,across hp.toPlanAt h hw,twin_access hp.toPlanAt h hw hδ]
    with n ho ha he P N hn s
  exact mirror_bound ho.1 (h.free n) ha ho.2 hp.small_pair hp.tiny_pair (he hn) s

theorem cauchy (hp : PairedAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, w.Clear n r D δ P N → ∀ s : Finset K,
      ∀ {J : Type} (a : Finset J) (c : J → ℝ) (U V : J → Legs),
      (∀ j ∈ a, inside (side w.axis (w.height n) (!w.above)) (U j) (V j)) →
      (∑ j ∈ a, c j * scaled (ν n) z n (fields D z n t) s (U j ++ P) (V j ++ N)) ^ 2 ≤
        (∑ j ∈ a, ∑ l ∈ a, c j * c l *
          gram (ν n) z n w.axis (w.height n) (U j) (V j) (U l) (V l)) *
            exteriorCostAt T Γ δ (P.length + N.length) := by
  have hu := (Harmonic.Spatial.unit_zero tendsto_id).eventually (ge_mem_nhds hδ)
  filter_upwards [exterior_le hp h hc hw hδ,(hp.support_side z hw).filter_mono Γ.late,
    hu.filter_mono Γ.late]
    with n he hf hn P N hP s J a c U V hi
  exact (inner_cauchy (h.free n) z n (hP.inside hn) (hf s) a c U V hi).trans
    (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (he hP s))
      ((h.free n).gram_sum_nonneg z n a c U V hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
