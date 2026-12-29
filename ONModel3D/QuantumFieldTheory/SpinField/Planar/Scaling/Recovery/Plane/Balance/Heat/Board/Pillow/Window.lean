module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Scale
import Mathlib.Tactic.Linarith

/-! A common comparison window for all lengths in the rectangular pillow. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

def Range (m : ℕ+) (B : ℝ) (x : ℕ+) : Prop :=
  m ≤ x ∧ (x.val : ℝ) ≤ B*m.val

theorem rectangle_range {m R : ℕ+} {B C s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hr : 2*m.val ≤ R.val) (hm : (m.val : ℝ) ≤ (R.val : ℝ)/2*s)
    (hB : 4*C*R.val ≤ B*m.val)
    {d a b c t L v w x : ℕ+} {g : ℕ}
    (hd : R ≤ d) (hD : d.val ≤ C*R.val)
    (ha : R ≤ a) (hA : a.val ≤ C*R.val)
    (hb : R ≤ b) (hb' : b.val ≤ C*R.val)
    (hc : R ≤ c) (hc' : c.val ≤ C*R.val)
    (ht : R ≤ t) (ht' : t.val ≤ C*R.val)
    (htg : t.val = 2*L.val+2*g) (hl : R ≤ L) (hg : R.val ≤ g)
    (hv : a.val = 2*v.val) (hw : b.val = 2*w.val) (hx : c.val = 2*x.val) :
    Range m B m ∧ Range m B d ∧ Range m B a ∧ Range m B b ∧ Range m B c ∧
      Range m B t ∧ Range m B (2*L) ∧ Range m B v ∧ Range m B w ∧ Range m B x ∧
      Range m B (2*d) ∧ Range m B (2*a) ∧ Range m B (2*d+2*a) ∧ Range m B (2*b+2*c) ∧
      (m.val : ℝ) ≤ g*s ∧ (m.val : ℝ) ≤ v.val*s ∧ (m.val : ℝ) ≤ w.val*s ∧ (m.val : ℝ) ≤ x.val*s := by
  have hmR : m ≤ R := show m.val ≤ R.val from by omega
  have hR₀ : 0 ≤ (R.val : ℝ) := Nat.cast_nonneg _
  have hCR : 0 ≤ C*(R.val : ℝ) := mul_nonneg hC.le hR₀
  have single {u : ℕ+} (hlo : m ≤ u) (hhi : (u.val : ℝ) ≤ C*R.val) : Range m B u :=
    ⟨hlo, by linarith only [hhi, hCR, hB]⟩
  have half {u y : ℕ+} (hlo : R ≤ u) (hhi : (u.val : ℝ) ≤ C*R.val) (he : u.val = 2*y.val) :
      Range m B y ∧ (m.val : ℝ) ≤ y.val*s := by
    have hRu : R.val ≤ u.val := hlo
    have hy : y.val ≤ u.val := by omega
    have hyR : (R.val : ℝ) ≤ 2*(y.val : ℝ) :=
      by exact_mod_cast (show R.val ≤ 2*y.val from by omega)
    refine ⟨single (show m.val ≤ y.val from by omega) ((Nat.cast_le.mpr hy).trans hhi), ?_⟩
    exact hm.trans (mul_le_mul_of_nonneg_right (by linarith only [hyR]) hs.le)
  have twice {u : ℕ+} (hlo : R ≤ u) (hhi : (u.val : ℝ) ≤ C*R.val) : Range m B (2*u) := by
    have hmu : m.val ≤ u.val := hmR.trans hlo
    refine ⟨show m.val ≤ 2*u.val from by omega, ?_⟩
    change (((2*u.val : ℕ) : ℝ)) ≤ B*m.val
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hhi, hCR, hB]
  have paired {u y : ℕ+} (hlo : R ≤ u) (hu : (u.val : ℝ) ≤ C*R.val)
      (hy : (y.val : ℝ) ≤ C*R.val) : Range m B (2*u+2*y) := by
    have hmu : m.val ≤ u.val := hmR.trans hlo
    refine ⟨show m.val ≤ 2*u.val+2*y.val from by omega, ?_⟩
    change (((2*u.val+2*y.val : ℕ) : ℝ)) ≤ B*m.val
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hu, hy, hB]
  have hmL : m.val ≤ L.val := hmR.trans hl
  have hLt : (2*L).val ≤ t.val := show 2*L.val ≤ t.val from by omega
  have hL : Range m B (2*L) := single (show m.val ≤ 2*L.val from by omega)
    ((Nat.cast_le.mpr hLt).trans ht')
  have hgR : (R.val : ℝ) ≤ g := by exact_mod_cast hg
  have hgs : (m.val : ℝ) ≤ g*s :=
    hm.trans (mul_le_mul_of_nonneg_right (by linarith only [hgR,hR₀]) hs.le)
  obtain ⟨hvr,hvs⟩ := half ha hA hv
  obtain ⟨hwr,hws⟩ := half hb hb' hw
  obtain ⟨hxr,hxs⟩ := half hc hc' hx
  have hmd : (m.val : ℝ) ≤ d.val := by exact_mod_cast (show m.val ≤ d.val from hmR.trans hd)
  exact ⟨single le_rfl (hmd.trans hD), single (hmR.trans hd) hD, single (hmR.trans ha) hA,
    single (hmR.trans hb) hb', single (hmR.trans hc) hc', single (hmR.trans ht) ht', hL,
    hvr, hwr, hxr, twice hd hD, twice ha hA, paired hd hD hA, paired hb hb' hc',
    hgs, hvs, hws, hxs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
