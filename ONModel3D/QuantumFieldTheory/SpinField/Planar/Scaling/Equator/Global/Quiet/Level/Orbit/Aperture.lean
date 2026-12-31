module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Bend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cut out a narrow rectangle on one shoulder and restore its
intersection with a tangent disk. Every new frontier point lies
inside the original height bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Metric Set Real
open Strong.Edge (band coord)
open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

def aperture (c : ℂ) (s e : ℝ) : Set ℂ :=
  ({z | 12*s < e*(coord c 1 z).re} ∩ {z | e*(coord c 1 z).re < 18*s}) ∩
    ({z | -s < (coord c 1 z).im} ∩ {z | (coord c 1 z).im < s})

variable {a b s e R : ℝ} {c z : ℂ} {N : Set ℂ}

theorem coord_real (c z : ℂ) : (coord c 1 z).re = z.re-c.re := by simp [coord]
theorem coord_imag (c z : ℂ) : (coord c 1 z).im = z.im-c.im := by simp [coord]

private theorem cont_real (c : ℂ) : Continuous fun z => (coord c 1 z).re := by
  simp only [coord_real]
  exact Complex.continuous_re.sub continuous_const

private theorem cont_imag (c : ℂ) : Continuous fun z => (coord c 1 z).im := by
  simp only [coord_imag]
  exact Complex.continuous_im.sub continuous_const

theorem aperture_open (c : ℂ) (s e : ℝ) : IsOpen (aperture c s e) :=
  ((isOpen_lt continuous_const (continuous_const.mul (cont_real c))).inter
    (isOpen_lt (continuous_const.mul (cont_real c)) continuous_const)).inter
      ((isOpen_lt continuous_const (cont_imag c)).inter (isOpen_lt (cont_imag c) continuous_const))

theorem aperture_band (hs : 0 < s) : aperture c s e ⊆ band c 1 s e :=
  fun z hz => ⟨hz.1,(abs_lt.mpr (show -s < (coord c 1 z).im ∧ (coord c 1 z).im < s from hz.2)).le.trans (by linarith only [hs])⟩

theorem aperture_bounds (hz : z ∈ closure (aperture c s e)) :
    12*s ≤ e*(coord c 1 z).re ∧ |(coord c 1 z).im| ≤ s := by
  refine closure_minimal (show aperture c s e ⊆
    {z | 12*s ≤ e*(coord c 1 z).re} ∩ {z | |(coord c 1 z).im| ≤ s} from
    fun z h => ⟨(show 12*s < e*(coord c 1 z).re from h.1.1).le,(abs_lt.mpr (show -s < (coord c 1 z).im ∧ (coord c 1 z).im < s from h.2)).le⟩) ?_ hz
  exact (isClosed_le continuous_const (continuous_const.mul (cont_real c))).inter
    (isClosed_le (cont_imag c).abs continuous_const)

theorem aperture_far (he : |e| = 1) (hz : z ∈ closure (aperture c s e)) : 12*s ≤ dist z c := by
  have hh := (aperture_bounds hz).1.trans (le_abs_self _)
  rw [abs_mul,he,one_mul] at hh
  exact hh.trans ((Complex.abs_re_le_norm _).trans_eq (Strong.Edge.norm_coord _ _ _))

namespace Bend

def mask (c : ℂ) (s e a b R : ℝ) : Set ℂ :=
  (closure (aperture c s e))ᶜ ∪ region c 1 a b R

theorem mask_open (c : ℂ) (s e a b R : ℝ) : IsOpen (mask c s e a b R) :=
  isClosed_closure.isOpen_compl.union isOpen_ball

theorem outside (hz : z ∉ mask c s e a b R) : z ∈ closure (aperture c s e) :=
  by_contra fun hh => hz (.inl hh)

theorem masked (h : Bend s a b R) (he : |e| = 1)
    (hn : ∀ z ∈ band c 1 s e, z ∈ N ↔ (coord c 1 z).im < a*(coord c 1 z).re+b) :
    Nonempty (Strong.Edge.Shoulder (N ∩ mask c s e a b R) c 1 s e) := by
  apply h.round he
  intro z hz
  constructor
  · rintro ⟨h₁,h₂|h₂⟩
    · have hy : (coord c 1 z).im < s := ((hn z hz).mp h₁).trans_le
        ((le_abs_self _).trans ((h.height he hz).trans (by linarith only [h.pos])))
      exact h.lower he hz (le_of_not_gt fun ht => h₂ (subset_closure ⟨hz.1,ht,hy⟩))
    exact h₂
  exact fun hh => ⟨(hn z hz).mpr (below h.length hh),.inr hh⟩

theorem region_mono (hr : 0 < R) {R' : ℝ} (hh : R ≤ R') :
    region c 1 a b R ⊆ region c 1 a b R' := by
  intro z hz
  exact (membership (hr.trans_le hh)).mpr (((membership hr).mp hz).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh zero_le_two)
      (sub_pos.mpr (below hr hz)).le))

theorem reaches (hs : 0 < s) (hz : (coord c 1 z).im < a*(coord c 1 z).re+b) :
    ∃ n : ℕ, z ∈ region c 1 a b (1000*s+n) := by
  set p := coord c 1 z
  obtain ⟨n,hn⟩ := exists_nat_gt ((p.re^2+(p.im-b)^2)/(2*(a*p.re+b-p.im)))
  have hd : 0 < a*p.re+b-p.im := sub_pos.mpr hz
  rw [div_lt_iff₀ (by positivity)] at hn
  refine ⟨n,(membership (by positivity : 0 < 1000*s+(n:ℝ))).mpr ?_⟩
  change p.re^2+(p.im-b)^2 < 2*(1000*s+n)*(a*p.re+b-p.im)
  linarith only [hn,mul_pos hs hd]

end Bend

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

theorem aperture_rim (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (c : ℂ) (s : ℝ) (he : |e| = 1) : Seam (planeNet G.net) (frontier (aperture c s e)) := by
  have hx (v : ℝ) := Biarc.line m hr (Or.inl (abs_pos.mp (show 0 < |e| by rw [he]; norm_num)) :
    e ≠ 0 ∨ (0:ℝ) ≠ 0) (v+e*c.re)
  refine rim_inter m (rim_inter m ((hx (12*s)).mono m ?_ isClosed_frontier)
    ((hx (18*s)).mono m ?_ isClosed_frontier))
    (rim_inter m ((Biarc.line_im m hr (-s+c.im)).mono m ?_ isClosed_frontier)
      ((Biarc.line_im m hr (s+c.im)).mono m ?_ isClosed_frontier))
  · intro z hz
    have h : 12*s = e*(coord c 1 z).re :=
      frontier_lt_subset_eq continuous_const (continuous_const.mul (cont_real c)) hz
    rw [coord_real] at h
    change e*z.re+0*z.im = _
    linarith only [h]
  · intro z hz
    have h : e*(coord c 1 z).re = 18*s :=
      frontier_lt_subset_eq (continuous_const.mul (cont_real c)) continuous_const hz
    rw [coord_real] at h
    change e*z.re+0*z.im = _
    linarith only [h]
  · intro z hz
    have h : -s = (coord c 1 z).im := frontier_lt_subset_eq continuous_const (cont_imag c) hz
    rw [coord_imag] at h
    change z.im = _
    linarith only [h]
  intro z hz
  have h : (coord c 1 z).im = s := frontier_lt_subset_eq (cont_imag c) continuous_const hz
  rw [coord_imag] at h
  change z.im = _
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
