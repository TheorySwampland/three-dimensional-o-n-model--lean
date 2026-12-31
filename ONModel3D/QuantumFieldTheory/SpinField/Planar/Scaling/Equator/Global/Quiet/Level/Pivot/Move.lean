module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import UniqueCFT.Entropy.Pulse.Transport

/-! A forward corridor common to every turn. It widens with distance
from the pivot so that its transverse windows never become narrow,
even when the outer radius is fixed and the pivot scale shrinks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

def corridor (r s : ℝ) := ball (0:ℂ) (2*r) ∩ {z : ℂ | 50*|z.im| < z.re+100*s}
def forwardZone (r s : ℝ) := ball (0:ℂ) (2*r) ∩ {z : ℂ | 20*|z.im| < z.re+200*s}

theorem corridor_open (r s : ℝ) : IsOpen (corridor r s) :=
  isOpen_ball.inter (isOpen_lt (continuous_const.mul Complex.continuous_im.abs)
    (Complex.continuous_re.add continuous_const))

variable {D L R Y : Set ℂ} {r l s t d : ℝ} {z : ℂ}

theorem corridor_rim {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (hp : 0 < r) (s : ℝ) : Seam (planeNet G.net) (frontier (corridor r s)) := by
  refine rim_inter m (Refined.Cell.disk m 0 (mul_pos two_pos hp)) ?_
  have hi (a : ℝ) := Biarc.line m hr (Or.inl (by norm_num : (-1:ℝ) ≠ 0) : (-1:ℝ) ≠ 0 ∨ a ≠ 0)
    (100*s)
  refine ((hi 50).union (hi (-50))).mono m ?_ isClosed_frontier
  intro z hz
  have he : 50*|z.im| = z.re+100*s := frontier_lt_subset_eq
    (continuous_const.mul Complex.continuous_im.abs)
    (Complex.continuous_re.add continuous_const) hz
  rcases le_total 0 z.im with h|h
  · rw [abs_of_nonneg h] at he
    exact .inl (show -1*z.re+50*z.im = 100*s by linarith only [he])
  rw [abs_of_nonpos h] at he
  exact .inr (show -1*z.re+ -50*z.im = 100*s by linarith only [he])

theorem corridor_room (hs : 0 < s) (ht : t ∈ Ioc 0 r) :
    ball (t:ℂ) (t/100) ⊆ corridor r s := by
  intro z hz
  have hh := dist_triangle z (t:ℂ) 0
  rw [dist_zero_right (t:ℂ),Complex.norm_real,Real.norm_of_nonneg ht.1.le] at hh
  have hx := Complex.abs_re_le_norm (z-(t:ℂ))
  have hy := Complex.abs_im_le_norm (z-(t:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re,← dist_eq_norm] at hx
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,← dist_eq_norm] at hy
  exact ⟨mem_ball.mpr (by linarith only [mem_ball.mp hz,hh,ht.1,ht.2]),
    show 50*|z.im| < z.re+100*s by
      linarith only [mem_ball.mp hz,hy,(abs_le.mp hx).1,hs,ht.1]⟩

theorem corridor_pivot (hs : s ∈ Ioc 0 r) : ball (0:ℂ) s ⊆ corridor r s := by
  intro z hz
  have hh := mem_ball_zero_iff.mp hz
  exact ⟨mem_ball_zero_iff.mpr (by linarith only [hs.1,hs.2,hh]),
    show 50*|z.im| < z.re+100*s by linarith only [hh,Complex.abs_im_le_norm z,
      (abs_le.mp (Complex.abs_re_le_norm z)).1,hs.1]⟩

theorem corridor_turn (ht : t ∈ short) (hs : 0 < s)
    (hz : z ∈ corridor r s) : spin (-t) z ∈ forwardZone r s := by
  have hu : 50*|z.im| < z.re+100*s := hz.2
  have hn : ‖z‖ ≤ z.re+|z.im|+200*s := by
    rcases le_total 0 z.re with h|h
    · simpa only [abs_of_nonneg h] using (Complex.norm_le_abs_re_add_abs_im z).trans
        (le_add_of_nonneg_right (by positivity : 0 ≤ 200*s))
    have hh := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonpos h] at hh
    linarith only [hh,hu,abs_nonneg z.im]
  have hx := spin_delta_re (-t) z
  have hy := spin_delta_im (-t) z
  rw [abs_neg,abs_of_nonneg ht.1] at hx hy
  refine ⟨mem_ball_zero_iff.mpr (by rw [spin_norm]; exact mem_ball_zero_iff.mp hz.1),?_⟩
  change 20*|(spin (-t) z).im| < (spin (-t) z).re+200*s
  have hi : |(spin (-t) z).im| ≤ |z.im|+t*‖z‖ := by
    linarith only [(abs_le.mp (abs_abs_sub_abs_le_abs_sub _ _ |>.trans hy)).2]
  linarith only [hi,(abs_le.mp hx).1,hu,hn,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z),
    abs_nonneg z.im,hs]

theorem corridor_visible (h : Band D Y r d) (ht : t ∈ short) (hs : 0 < s)
    (hu' : t ≤ 1/1000) (hd : d ≤ 1/1000) (hp : Thin D r) : swing Y t ⊆ corridor r s := by
  intro z hz
  have hu := h.radius _ hz
  have hh := h.right _ hz
  obtain ⟨x,hx,hx',hx''⟩ := h.inner _ hz
  obtain ⟨y,hy,hy',hy''⟩ := h.outer _ hz
  rw [spin_norm] at hu hh hx'' hy''
  have hr := (norm_nonneg _).trans_lt hu
  have hm := hp.high _ hx (by linarith only [hx',hr])
  have hk := hp.low _ hy (by linarith only [hy',hr])
  have hx₀ := norm_le_norm_sub_add x (spin (-t) z)
  have hy₀ := norm_le_norm_sub_add y (spin (-t) z)
  rw [spin_norm] at hx₀ hy₀
  have hx₁ := near_im (spin (-t) z) x
  rw [norm_sub_rev] at hx₁
  have hy₁ := near_im y (spin (-t) z)
  have hb := mul_le_mul_of_nonneg_right hd (norm_nonneg z)
  have hv : |(spin (-t) z).im| ≤ ‖z‖/1000 := by
    apply abs_le.mpr
    constructor <;> linarith only [hb,hx₀,hy₀,hx₁,hy₁,hx'',hy'',hm,hk,norm_nonneg z]
  have ha := spin_delta_re (-t) z
  have hc := spin_delta_im (-t) z
  rw [abs_neg,abs_of_nonneg ht.1] at ha hc
  have hi := abs_abs_sub_abs_le_abs_sub _ _ |>.trans hc
  refine ⟨mem_ball_zero_iff.mpr (by linarith only [hu,hr]),?_⟩
  change 50*|z.im| < z.re+100*s
  have hn := (abs_le.mp hi).1
  linarith only [hv,hn,(abs_le.mp ha).2,hh,
    mul_le_mul_of_nonneg_right hu' (norm_nonneg z),norm_nonneg z,hs]

theorem swing_closure (t : ℝ) (hz : spin (-t) z ∈ closure Y) :
    z ∈ closure (swing Y t) := by
  rw [swing,← spin_image]
  have hh := image_closure_subset_closure_image (spin_continuous t)
    (mem_image_of_mem _ hz)
  rwa [spin_redo] at hh

theorem corridor_track (h : Shallow D r) (ha : IsOpen D)
    (hb : Band D Y r d) (hp : Thin D r) (hs : 0 < s)
    (hl : l ∈ short) (hl' : l ≤ 1/1000) (hd : 0 < d) (hi : d ≤ l/4)
    (he : R ∩ forwardZone r s ⊆ L)
    (hc : R ∩ forwardZone r s ⊆ D ∩ ball 0 r)
    (hf : ((D ∩ ball 0 r) ∩ forwardZone r s) \ closure Y ⊆ R) :
    Track D (corridor r s) L R Y r l d := by
  have ht (t : ℝ) (ht : t ∈ Icc 0 l) : t ∈ short := ⟨ht.1,ht.2.trans hl.2⟩
  refine ⟨h,hb,ha,hl,hd,hi,fun t h' => corridor_visible hb (ht t h') hs (h'.2.trans hl')
    (by linarith only [hi,hl']) hp,?_,?_,?_⟩
  · exact fun t h' _ hz => he ⟨hz.1,corridor_turn (ht t h') hs hz.2⟩
  · intro t h' z hz
    obtain ⟨hz₁,hz₂⟩ := hc ⟨hz.1,corridor_turn (ht t h') hs hz.2⟩
    exact ⟨hz₁,mem_ball_zero_iff.mpr ((spin_norm (-t) z).symm.trans_lt (mem_ball_zero_iff.mp hz₂))⟩
  intro t h' z hz ho hy
  exact hf ⟨⟨⟨ho.1,mem_ball_zero_iff.mpr
    ((spin_norm (-t) z).trans_lt (mem_ball_zero_iff.mp ho.2))⟩,
    corridor_turn (ht t h') hs hz⟩,fun h => hy (swing_closure t h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! Read a pivot increment in the original physical chart. Its three
regions are represented by subsets of the sphere. Only their common
neighborhood at the pivot is transported. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Metric Set Biarc Loop.Time
open Strong.Hinge (arc Paid)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {f : Frame} {L R Y : Set Space} {A : Set ℂ} {r l s g a d b C : ℝ}

def Local (f : Frame) (L : Set Space) := ∀ y ∈ L, ‖y-f.base‖ < 1/100

theorem Local.inside (h : Local f L) : chart f ⁻¹' L ⊆ (axis 0).disk (1/100) := by
  intro z hz
  change ‖stereo z-(axis 0).base‖ < _
  rw [axis_base,← chart_dist f z 0,chart_zero]
  exact h _ hz

theorem Local.bounded (h : Local f L) : Bornology.IsBounded (chart f ⁻¹' L) :=
  ((axis 0).disk_bounded (show -(3/4:ℝ) ≤ (axis 0).base 0 by
    change -(3/4:ℝ) ≤ 1; norm_num) le_rfl).subset h.inside

theorem Local.mono (h : Local f R) (hi : L ⊆ R) : Local f L := fun _ hz => h _ (hi hz)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

theorem Local.image (h : Local f L) (m : Frame.Move G ξ (axis 0) f) :
    m.send '' (chart f ⁻¹' L) = stereo ⁻¹' L := by
  refine Subset.antisymm (image_subset_iff.mpr ?_) ?_
  · intro z hz
    change stereo (m.send z) ∈ L
    rw [move_chart m (h.inside hz)]
    exact hz
  intro z hz
  have hi : z ∈ f.disk (1/100) := h _ hz
  refine ⟨m.back z,?_,m.right hi⟩
  change chart f (m.back z) ∈ L
  rw [← move_chart m (m.returns hi),m.right hi]
  exact hz

theorem charge_chart (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (v : Vacuum (ξ T)) (hf : -(3/4:ℝ) ≤ f.base 0)
    (ho : IsOpen L) (ho' : IsOpen R) (hy : IsOpen Y)
    (he : L ⊆ R) (hR : Local f R) (hY : Local f Y) :
    chargeAt (ξ T) (𝓜 (stereo ⁻¹' L)) (𝓜 (stereo ⁻¹' R)) (𝓜 (stereo ⁻¹' Y)) =
      chargeAt (ξ T) (𝓜 (chart f ⁻¹' L)) (𝓜 (chart f ⁻¹' R)) (𝓜 (chart f ⁻¹' Y)) := by
  have hp : -(3/4:ℝ) ≤ (axis 0).base 0 := by change -(3/4:ℝ) ≤ 1; norm_num
  obtain ⟨m⟩ := Frame.change_frame hr hl hp hf
  have hL := hR.mono he
  rw [← chargeAt_fixed m.unitary v.unit (m.source T) (𝓜 (chart f ⁻¹' L))
    (𝓜 (chart f ⁻¹' R)) (𝓜 (chart f ⁻¹' Y)),
    m.image (ho.preimage (chart_continuous f)) hL.inside,
    m.image (ho'.preimage (chart_continuous f)) hR.inside,
    m.image (hy.preimage (chart_continuous f)) hY.inside,hL.image m,hR.image m,hY.image m]

theorem chart_price [TopologicalSpace.SeparableSpace H]
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hC : 0 ≤ C) (hu : Uniform (ξ T) 𝓜 C) (hf : -(3/4:ℝ) ≤ f.base 0)
    (ho : IsOpen L) (ho' : IsOpen R) (hy : IsOpen Y) (he : L ⊆ R) (hd : Disjoint (chart f ⁻¹' R) (chart f ⁻¹' Y))
    (hR : Local f R) (hY : Local f Y)
    (h : Path A (corridor r s) r l s) (hg : Shallow A r) (ha : IsOpen A)
    (hs : Seam 𝓜 (frontier A)) (hs' : Seam 𝓜 (frontier (sector A r l)))
    (hb : Band A (chart f ⁻¹' Y) r d) (hl' : l ∈ short) (hd' : 0 < d) (hi : d ≤ l/4)
    (he' : (chart f ⁻¹' R) ∩ forwardZone r s ⊆ chart f ⁻¹' L)
    (hc' : (chart f ⁻¹' R) ∩ forwardZone r s ⊆ A ∩ ball 0 r)
    (hh : ((A ∩ ball 0 r) ∩ forwardZone r s) \ closure (chart f ⁻¹' Y) ⊆ chart f ⁻¹' R)
    (h₁ : |a| ≤ 11) (h₂ : 0 < g) (h₃ : 10000000*g ≤ s)
    (h₄ : (chart f ⁻¹' R) ∩ ball 0 (2*s) = arc (axis 0) a ∩ ball 0 (2*s))
    (h₅ : Disjoint (chart f ⁻¹' Y) (ball 0 (2*s)))
    (hp : Paid (ξ T) 𝓜 (s/2) (4*g) (-a) b) :
    chargeAt (ξ T) (𝓜 (stereo ⁻¹' L)) (𝓜 (stereo ⁻¹' R)) (𝓜 (stereo ⁻¹' Y)) ≤
      ENNReal.ofReal (4*d/l) * ENNReal.ofReal ((10^15 * log (exp 1/g))*C) + ENNReal.ofReal b := by
  rw [charge_chart hr hl v hf ho ho' hy he hR hY]
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hh' := h.thin (t := 0) (by norm_num)
  rw [swing_zero] at hh'
  have ht := corridor_track hg ha hb hh' h.width.1 hl'
    (by linarith only [h.time]) hd' hi he' hc' hh
  exact ht.price h q v hr hc (ho.preimage (chart_continuous f))
    (ho'.preimage (chart_continuous f)) (hy.preimage (chart_continuous f))
    (corridor_open r s) hR.bounded (preimage_mono he) hd
    (corridor_rim m hr h.size.1 s) hs' hs hC hu h₁ h₂ h₃ h₄ h₅ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
