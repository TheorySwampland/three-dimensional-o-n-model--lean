module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance.Impulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the geometric clearance first, so the bound for
each arc of the finite polygon is uniform over the thermal band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance

open Filter Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open UniqueCFT.Geometry (angleWidth)
open Equator Equator.Loop Equator.Loop.Probe
open Equator.Quiet Equator.Quiet.Price

section

open Equator.Quiet.Price.Arc

variable {n k : ℕ}

private theorem common_arc (hn : 0 < n) (hk : 0 < k) (ht : k+2 ≤ 12*n) :
    ∃ δ ∈ Ioc (0:ℝ) (1/8), ∀ (S : Finset Sweep.Site → ℝ) {R r : ℝ}, 0 < r → R ∈ Icc r (2*r) →
      ∃ A B T, Shape R r δ False A B T ∧
        Quiet.twin S (R+r) r n k = Arm.Slot.charge S A B T := by
  let h := Loop.arc n
  let u := (k:ℝ)*h/2
  have hh : 0 < h := Loop.Lattice.angle_pos hn
  have hu : 0 < u := div_pos (mul_pos (Nat.cast_pos.mpr hk) hh) two_pos
  have hku : h ≤ 2*u := by
    have hb := le_mul_of_one_le_left hh.le (Nat.one_le_cast.mpr hk)
    dsimp only [u]
    linarith only [hb]
  have hspan : h+u ≤ 3*π/4 := by
    have hb := Quiet.total hn ht
    change h + (k:ℝ)*h + h ≤ π+π/2 at hb
    dsimp only [u]
    linarith only [hb]
  have hhπ : h < π := by
    have hb := le_mul_of_one_le_left hh.le (Nat.one_le_cast.mpr hn)
    change h ≤ (n:ℝ)*Loop.arc n at hb
    rw [Loop.Lattice.width hn,angleWidth] at hb
    linarith only [hb,pi_pos]
  have hsin := sin_pos_of_pos_of_lt_pi hh hhπ
  have hv : 0 < min u (π/4) := lt_min hu (by positivity)
  have hv' : min u (π/4) < π := (min_le_right ..).trans_lt (by linarith only [pi_pos])
  let δ := min (1/8:ℝ) (min (sin h/32) (sin (min u (π/4))))
  have hδ : δ ∈ Ioc (0:ℝ) (1/8) :=
    ⟨lt_min (by norm_num) (lt_min (by positivity) (sin_pos_of_pos_of_lt_pi hv hv')),min_le_left ..⟩
  have hcut : δ ≤ sin (min u (π/4)) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,hδ,?_⟩
  intro S R r hr hR
  let d := R+r
  have hg : Gap d r := ⟨hr,by dsimp [d]; linarith only [hr,hR.1]⟩
  have hclear : δ*r ≤ r/32*sin h := by
    have hb : δ ≤ sin h/32 := (min_le_right ..).trans (min_le_left ..)
    exact (mul_le_mul_of_nonneg_right hb hr.le).trans_eq (by ring)
  refine ⟨first d r h u,base d r h u,last d r h u,?_,?_⟩
  · refine ⟨hr,hR.1,hR.2,hδ,first_window ..,base_window ..,last_window ..,?_,?_,?_,?_,?_,?_⟩
    · exact disjoint_left.mpr fun _ ha hb => ha.2 hb.2
    · exact disjoint_left.mpr fun _ hz hb => hz.2 hb.1
    · intro z hz
      have hz' : z ∈ firstPatch d r h u := hz.elim (fun h => h.1) (fun h => h.1)
      have hl := (radial_bounds hg.large (show z ∈ region d r (π/2-u-h) (π/2+u) from hz')).2
      dsimp only [d] at hl
      linarith only [hl,hR.2]
    · exact fun _ hz => hclear.trans (first_clearance hg hh hku hspan hz)
    · exact fun _ hz => (last_clearance hg hh hku hspan hz).trans (neg_le_neg hclear)
    · intro z hz
      simpa only [or_false] using section_mem hr hR.1 hh.le hu hspan hδ hcut hz
  rw [Equator.Quiet.Price.Arc.charge_eq S hg hh.le hu.le hspan,show 2*u = (k:ℝ)*h by dsimp [u]; ring]
  rfl

end

private theorem common_pole (τ : Length.Band) :
    ∀ R r : ℝ, 0 < r → r < R → R < 2*r →
      ∃ A B T, Shape R r (1/8) True A B T ∧
        -Arm.Slot.charge (entropy τ) A B T ≤ Loop.Ratio.pole (entropy τ) R r := by
  intro R r hr hR hu
  have hs := strip τ
  refine ⟨_,_,_,Pole.shape hs.translate hr hR.le hu.le,?_⟩
  have h₁ : Sweep.Window (long₁ (R+r) r) := ArcLoop.window ..
  have h₂ : Sweep.Window (long₂ (R+r) r) := ArcLoop.window ..
  rw [← Equator.Contact.rotated (Pole.pull hs.translate) (h₂.sdiff h₁) (h₁.inter h₂) (h₁.sdiff h₂)]
  exact Pole.lower hs ⟨hr,by linarith only [hr,hR]⟩

variable {ρ : ProbabilityMeasure ℝ}
    {T p x a : ℝ}

theorem twin_price (hIn : Surface.Drift.Input)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (ht : k+2 ≤ 12*n) :
    ∃ D : ℝ, ∀ τ : Length.Band, ∀ R r, 0 < r → r < R → R < 2*r →
      twin (Surface.entropy τ) (R+r) r n k ≤ D := by
  obtain ⟨d,hd,h⟩ := common_arc hn hk ht
  obtain ⟨D,hD⟩ := Surface.Fixed.Advance.Price.slit_bound hIn hd
  refine ⟨D,fun τ R r hr hR hu => ?_⟩
  obtain ⟨_,_,_,g,he⟩ := h (entropy τ) hr ⟨hR.le,hu.le⟩
  exact he.trans_le (hD τ g)

theorem value_lower (hIn : Surface.Drift.Input) (n : ℕ) (hn : 0 < n) :
    ∃ D : ℝ, ∀ τ : Length.Band, ∀ R r, 0 < r → r < R → R < 2*r →
      -D ≤ Lattice.value (Surface.entropy τ) R r n := by
  have hd : (1:ℝ)/8 ∈ Ioc (0:ℝ) (1/8) := by norm_num
  obtain ⟨D,hD⟩ := Surface.Fixed.Advance.Price.slit_bound hIn hd
  have hf (k : ℕ) : ∃ E : ℝ, 0 < k → k+2 ≤ 12*n →
      ∀ τ : Length.Band, ∀ R r, 0 < r → r < R → R < 2*r → twin (Surface.entropy τ) (R+r) r n k ≤ E := by
    by_cases hk : 0 < k ∧ k+2 ≤ 12*n
    · obtain ⟨E,hE⟩ := twin_price hIn hn hk.1 hk.2
      exact ⟨E,fun _ _ => hE⟩
    exact ⟨0,fun h₁ h₂ => (hk ⟨h₁,h₂⟩).elim⟩
  choose E hE using hf
  refine ⟨D + 2 * ∑ l ∈ Finset.Ioc (4*n) (12*n), prefixCost E (l-2),?_⟩
  intro τ R r hr hR hu
  obtain ⟨_,_,_,g,he⟩ := common_pole τ R r hr hR hu
  have h₀ := (neg_le_neg (hD τ g)).trans he
  rw [Quiet.value (Surface.strip τ).site ⟨hr,by linarith only [hr,hR]⟩ hn,
    reading,neg_add,← sub_eq_add_neg]
  refine sub_le_sub h₀ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) zero_le_two)
  intro l hl
  obtain ⟨_,hl⟩ := Finset.mem_Ioc.mp hl
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hk,hk'⟩ := Finset.mem_Ioc.mp hk
  exact hE k hk (by omega) τ R r hr hR hu

theorem fixed_price (hIn : Surface.Drift.Input)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) (hT : 0 < T)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (π/2)) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : Length.Band, ∀ s,
      |test ρ T n s (fun R r => impulse (Surface.entropy τ) R r - central (Surface.entropy τ) R r a)| ≤
        K*(1+∫ u in (0:ℝ)..T, Equator.Loop.Time.Fixed.budget (Surface.entropy τ) p x (s+u)) :=
  fixed_of_value hIn hρ hT hp hx ha n (value_lower hIn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance
end
