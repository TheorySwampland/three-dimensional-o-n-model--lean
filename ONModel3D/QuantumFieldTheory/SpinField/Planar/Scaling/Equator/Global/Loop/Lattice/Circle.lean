module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Arc

/-! The full integer table of endpoint charges. Its internal angular
increments cancel before taking a limit in the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop


variable {S : Finset Sweep.Site → ℝ} {R r d M C a : ℝ} {n l : ℕ}

theorem width (hn : 0 < n) : (n:ℝ) * Loop.arc n = angleWidth := by
  unfold Loop.arc angleWidth
  field_simp

theorem angle_pos (hn : 0 < n) : 0 < Loop.arc n := by
  unfold Loop.arc
  positivity

def endpoint (S : Finset Sweep.Site → ℝ) (d r : ℝ) (n l : ℕ) :=
  charge S d r (Loop.arc n) (Loop.arc n) (((l:ℝ)-2)*Loop.arc n)

theorem endpoint_eq (S : Finset Sweep.Site → ℝ) (h : Gap d r) (hn : 0 < n)
    (hl : l ∈ Finset.Ioc (4*n) (12*n)) :
    let F := entropy S d r
    let u := Loop.arc n
    endpoint S d r n l = F (2*u) - F u - (F (l*u) - F ((l-1:ℕ)*u)) := by
  obtain ⟨hl,hl'⟩ := Finset.mem_Ioc.mp hl
  have hu := angle_pos hn
  have hlo : (2:ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have hhi : (l:ℝ) ≤ 12*n := by exact_mod_cast hl'
  have hm := mul_le_mul_of_nonneg_right hhi hu.le
  rw [mul_assoc, width hn] at hm
  unfold angleWidth at hm
  dsimp only
  rw [endpoint, charge_eq S h hu.le hu.le (mul_nonneg (sub_nonneg.mpr hlo) hu.le)
    (by linarith only [hm]), Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
  ring_nf

theorem telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ l ∈ Finset.Ioc a b, (f l - f (l-1)) = f b - f a := by
  rw [← Finset.sum_Ico_sub f hab]
  exact Finset.sum_bij' (fun i _ => i-1) (fun j _ => j+1)
    (by simp only [Finset.mem_Ico, Finset.mem_Ioc]; intros; omega)
    (by simp only [Finset.mem_Ico, Finset.mem_Ioc]; intros; omega)
    (by simp only [Finset.mem_Ioc]; intros; omega)
    (by intros; omega)
    (fun i hi => by rw [Nat.sub_add_cancel (by have := (Finset.mem_Ioc.mp hi).1; omega)])

theorem sum_endpoint (S : Finset Sweep.Site → ℝ) (h : Gap d r) (hn : 0 < n) :
    let F := entropy S d r
    let u := Loop.arc n
    ∑ l ∈ Finset.Ioc (4*n) (12*n), endpoint S d r n l =
      8 * n * (F (2*u) - F u) - (F (12*angleWidth) - F (4*angleWidth)) := by
  dsimp only
  rw [Finset.sum_congr rfl (fun l hl => endpoint_eq S h hn hl), Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Ioc, show 12*n - 4*n = 8*n by omega, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, telescope (fun j => entropy S d r (j*Loop.arc n)) _ _ (by omega),
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
    mul_assoc (12:ℝ), mul_assoc (4:ℝ), width hn]

def value (S : Finset Sweep.Site → ℝ) (R r : ℝ) (n : ℕ) :=
  diskCost S R + diskCost S (R + 2*r) -
    16 * n * (entropy S (R+r) r (2 * Loop.arc n) - entropy S (R+r) r (Loop.arc n))

theorem value_eq (hb : SiteBound S M) (h : Gap (R+r) r) (hn : 0 < n) :
    value S R r n = (actual S h).contact -
      2 * ∑ l ∈ Finset.Ioc (4*n) (12*n), endpoint S (R+r) r n l := by
  have hR : 0 < R := by linarith only [h.pos,h.margin]
  have he := (actual S h).close
  change planeReading S (Metric.closedBall 0 R) +
    planeReading S ((Metric.ball 0 (R + 2*r))ᶜ)ᶜ =
    2 * (entropy S (R+r) r (12 * angleWidth) - entropy S (R+r) r (4 * angleWidth)) +
    (actual S h).contact at he
  rw [compl_compl, planeReading_inner hb hR, planeReading_eq (window_ball _ _)] at he
  rw [value, sum_endpoint S h hn]
  unfold diskCost at *
  linarith only [he]

theorem value_le (hs : StripEntropy S M) (he : ExteriorMonotone S) (hd : DiskExterior S C a)
    (h : Gap (R+r) r) (hu : R ≤ 2*r) (hn : 0 < n) :
    value S R r n ≤ 2 * separatorBound M C a := by
  have hR : 0 < R := by linarith only [h.pos,h.margin]
  have hl : r ≤ 2*R := by linarith only [h.margin]
  rw [value_eq hs.site h hn]
  apply le_trans _ ((actual_placed S h).info hd hs he hR h.pos hl hu)
  have hnn : 0 ≤ ∑ l ∈ Finset.Ioc (4*n) (12*n), endpoint S (R+r) r n l :=
    Finset.sum_nonneg fun _ _ => charge_nonneg hs.submod _ _ _ _ _
  exact (sub_le_self _ (mul_nonneg zero_le_two hnn)).trans
    (sub_le_self _ (actual_positive hs.submod h).gap)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice
end
