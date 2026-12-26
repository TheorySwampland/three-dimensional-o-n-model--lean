module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.High

/-! Integrated high/low decomposition with an arbitrary observable weight. The
correction is paid at its prior mean by the tower identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram
open Moderate.Record (continuous_dyadicAction readings local_difference continuous_difference)
open Moderate.Variance (Tame)

theorem Coins.mean_bound {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {R : ℕ} {H : Config T N → ℝ} {P : Plan T R} {g : Table T R N} {c : ℝ}
    (hp : Coins P) (hH : Continuous H) (h : ∀ x ω, mean H (g x ω) ≤ c) : avg H P g ≤ c :=
  (hp.avg_compare (g := fun _ _ _ => c) (fun x ω =>
    (h x ω).trans_eq (LayerBridge.Capacity.mean_const hH c).symm)).trans_eq
      (Sweep.avg_const P hH c)

variable {N : ℕ+} {a b : Fin N} {k R : ℕ} {hab : a ≠ b} {β s h v C K X : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R} {κ : Type} [Fintype κ]
  {D : Channel (DyadicTorus k → Spin N) κ}

theorem Model.split (m : Model hab β s h P j v C)
    (D : Channel (DyadicTorus k → Spin N) κ)
    {F : Spin N → ℝ} (hF : F ∈ readings hab) {i : ℕ} (hX : Information.Scale k i X)
    {r : Fin R} {w : Table (DyadicTorus k) R N} (hw : Weight hab (dyadicAction β a b k s h) P r w) :
    let H := dyadicAction β a b k s h
    let hH := continuous_dyadicAction β a b k s h
    let M := priorLaw β a b k s h
    risk hab hH P j D w (deviation M F) ≤
      2 * full hab hH P j D (local_difference F (2 ^ i)) +
      16 * X * Real.log v ^ 2 * avg H P w + (128 * Real.exp (242 * C) * X * v + 4 * v) := by
  intro H hH M
  have hc := m.regular.continuous F hF
  let U := local_difference F (2 ^ i) (k := k)
  let G (x : DyadicTorus k) := correction M v X F i x
  have hG (x) : Continuous (G x) := correction_continuous M v X hc i x
  let B : Table (DyadicTorus k) R N := fun x ω σ => terminal hab hH P j ω σ (G x)
  have hb : avg H P B ≤ 128 * Real.exp (242 * C) * X * v + 4 * v := by
    refine m.coins.mean_bound hH fun x ω => ?_
    have he : mean H (B x ω) = M (G x) :=
      (terminal_mean hab hH P j (hG x) ω).trans (Record.integral_lattice (hG x)).symm
    exact he.trans_le ((hX.correction_bound m.regular m.constant hF m.pos x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left m.area (by norm_num))))
  have ht (x ω) : Tame (w x ω) := weight_bounded hab P r x ω hw
  let L := 16 * X * Real.log v ^ 2
  let A : Table (DyadicTorus k) R N := fun x ω σ => D.gain (terminal hab hH P j ω σ) (U x)
  have ha (x ω) : Tame (A x ω) :=
    terminal_gain_tame hab hH P j D (continuous_difference hc (2 ^ i) x) ω
  have hu (x ω) := ((ha x ω).const_mul 2).add ((ht x ω).const_mul L)
  have hv (x ω) : Tame (B x ω) := terminal_tame hab hH P j (hG x) ω
  have h₁ := m.coins.avg_mono hH
    (fun x ω => tame_mul (ht x ω) (terminal_gain_tame hab hH P j D (deviation_continuous M hc x) ω))
    (fun x ω => (hu x ω).add (hv x ω))
    (fun x ω σ => split_weighted m.regular m.constant hF m.pos hX.positive
      (hw.nonneg x ω σ) (hw.le_one x ω σ) D (terminal hab hH P j ω σ) x i)
  rw [Sweep.avg_add P hH hu hv,
    Sweep.avg_add P hH (fun x ω => (ha x ω).const_mul _) (fun x ω => (ht x ω).const_mul _),
    Sweep.avg_const_mul, Sweep.avg_const_mul] at h₁
  exact h₁.trans (add_le_add le_rfl hb)

theorem Model.decomposition (m : Model hab β s h P j v C) (hl : Level hab β s h P j v K)
    (q : Budget (priorLaw β a b k s h) (readings hab) D)
    {F : Spin N → ℝ} (hF : F ∈ readings hab) (hX : 0 < X) (hx : X ≤ 1)
    (hz : v + q.strength ≤ X ^ 2)
    {r : Fin R} {w : Table (DyadicTorus k) R N} (hw : Weight hab (dyadicAction β a b k s h) P r w) :
    risk hab (continuous_dyadicAction β a b k s h) P j D w (deviation (priorLaw β a b k s h) F) ≤
      2 * (highConstant C * (v + q.strength) * K / X) +
      16 * X * Real.log v ^ 2 * avg (dyadicAction β a b k s h) P w +
      (128 * Real.exp (242 * C) * X * v + 4 * v) := by
  obtain ⟨i,hi⟩ := Information.exists_scale k hX hx
  have hu : ((2 ^ i : ℕ) : ℝ) ≤ X⁻¹ := by simpa using hi.upper
  have hh := m.high hl q hF hX hz (by positivity : 0 < 2 ^ i) hu
  exact (m.split D hF hi hw).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) le_rfl) le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
