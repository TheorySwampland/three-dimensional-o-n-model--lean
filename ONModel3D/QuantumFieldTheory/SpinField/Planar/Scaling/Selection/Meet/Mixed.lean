module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Jet

/-! A stationary letter law cancels at the two adjacent readings. The
accuracy threshold is fixed before taking the limit of visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

variable {ι α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    {y : ι → E} {a w : ι → ℝ} {k N M : ℕ}
    {f : ι → FormalMultilinearSeries ℝ E E}
    {p : ι → α} {X : α → E} {K : α → α}

/-- Evaluate a fixed cylinder of the actual expansion against a
stationary zero-order record. The order threshold may depend on accuracy. -/
def Readout (l : Filter ι) (y : ι → E) (a : ι → ℝ) (z : ι → E)
    (q : ι → FormalMultilinearSeries ℝ E E) : Prop :=
  ∀ R : ℕ, ∀ᶠ m in atTop,
    (fun s => jet q m y s - z s) =O[l] fun s => a s ^ R

/-- Same channel, same letter readings, at the two adjacent layers. No
positive-degree coefficient is required for the stationary law. -/
def Mixed (l : Filter ι) (y : ι → E) (a : ι → ℝ)
    (X : α → E) (K : α → α) (p : ι → α) (f : ι → FormalMultilinearSeries ℝ E E) : Prop :=
  (∀ᶠ s in l, K (p s) = p s) ∧
  ∃ q₀ q₁ : ι → FormalMultilinearSeries ℝ E E,
    Readout l y a (fun s => X (p s)) q₀ ∧
    Readout l y a (fun s => X (K (p s))) q₁ ∧
    (∀ᶠ s in l, f s = q₁ s - q₀ s)

theorem Mixed.high (hm : Mixed l y a X K p f) (R : ℕ) :
    ∀ᶠ m in atTop, jet f m y =O[l] fun s => a s ^ R := by
  obtain ⟨hs, q₀, q₁, h₀, h₁, hf⟩ := hm
  filter_upwards [h₀ R, h₁ R] with m hz ho
  refine (ho.sub hz).congr' ?_ EventuallyEq.rfl
  filter_upwards [hs, hf] with s he hq
  rw [he, sub_sub_sub_cancel_right]
  simp only [jet_eq_sum, term, hq, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
    sum_sub_distrib]

/-- Mixed letter drift at any prescribed degree. Only the coefficients
of the difference of the two moving readings need to be bounded. -/
theorem Mixed.drift (hm : Mixed l y (scale y w M) X K p f) (hf : BoundedCoeff l f)
    (h : Small l y w) (hM : N ≤ M) (k : ℕ) : jet f k y =O[l] error y w k N := by
  obtain ⟨m, hkm, hh⟩ := ((eventually_ge_atTop k).and (hm.high (k+1))).exists
  have h₁ := hh.trans (h.scale_power hM (Nat.lt_succ_self k))
  exact ((hf.tail h.displacement hkm).trans (h.power k N)).congr_of_sub.mp h₁

/-- A fixed reading may also be weakened to a prescribed order on its own. -/
theorem Readout.lower {q : ι → FormalMultilinearSeries ℝ E E} {z : ι → E}
    (hr : Readout l y (scale y w M) z q) (hq : BoundedCoeff l q) (h : Small l y w)
    (hM : N ≤ M) (k : ℕ) :
    (fun s => jet q k y s - z s) =O[l] error y w k N := by
  obtain ⟨m, hkm, hh⟩ := ((eventually_ge_atTop k).and (hr (k+1))).exists
  exact hq.lower h hM (Nat.lt_succ_self k) hkm hh

omit [NormedSpace ℝ E] in
theorem Small.of_readings {q : ι → α} {z : E}
    (hp : Tendsto (fun s => X (p s)) l (𝓝 z))
    (hq : Tendsto (fun s => X (q s)) l (𝓝 z))
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ w s) :
    Small l (fun s => X (p s) - X (q s)) w :=
  ⟨by simpa only [sub_self] using hp.sub hq, hw, hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
