module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Gauge.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Gauge.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gauge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Row

/-! Realize the marked field on the thinned mesh. The row estimate
comes from the box bound in the very same free state. At large
physical radii the estimate uses only the quadratic envelope. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open FirstZero.Return (Tail)
open Return (Schedule Family Sparse)
open scoped Topology

variable {D α B : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2}
    {E : Set ℕ} {V U : Tail} {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

open Collision (UnitFn adjust)
open Collision.Ring (Gauge spinUnit link cube avg cube_near avg_le_of_scaled_sum)
open Harmonic.Spatial (point unit_pos)
open FirstZero.Orbit (change)
open IntegerCharge.Growth.Price (Shape)
open Reheat (profile)
open Return (Path Active BoxBound Control Realized state spinUnit_adjust
  link_adjust lattice_near lattice_edge)
open QFTInfra.Foundation (Point)

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {S : LatticeFamily}

theorem row_bound (hν : ∀ n, Active (ν n)) (hbox : BoxBound ν z Γ)
    (ha : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.rate t ≤ Γ.rate r) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in Γ.net,
      ∀ x : Point 2, ∀ i ∈ cube n x r, avg n x r (link (ν n) z n i) ≤ C * Γ.rate r := by
  obtain ⟨C,hC,hbox⟩ := hbox
  refine ⟨C * 4^3,by positivity,fun r hr => ?_⟩
  have h₄ : 0 < 4*r := by positivity
  filter_upwards [(cube_near hr).filter_mono Γ.late,hbox _ h₄] with n hnear hn x i hi
  have hd (j : Site) (hj : j ∈ cube n x r) : dist (point n i) (point n j) ≤ 4*r :=
    (dist_triangle_right _ _ x).trans
      ((add_le_add (hnear x i hi) (hnear x j hj)).trans_eq (by ring))
  have hu := mul_le_mul_of_nonneg_left (Return.sum_link (hν n) z h₄.le hd)
    (pow_pos (unit_pos n) 3).le
  rw [← mul_assoc] at hu
  refine avg_le_of_scaled_sum hr (mul_nonneg (by positivity) (Γ.pos hr).le) ?_
  have hf := ha hr (show r ≤ 4*r by linarith only [hr])
  exact (hu.trans hn).trans ((mul_le_mul_of_nonneg_left hf
    (mul_nonneg hC.le (pow_pos h₄ 3).le)).trans_eq (by ring))

theorem adjusted_box (h : Sparse b u P U) (hα : 0 < α) (hB : 0 < B)
    (hh : ∀ᶠ i in atTop, Charge.Regular (X (b (u i))) (1+α) B (2^(u i)))
    (d : Spacing) (hs : Shape (profile P)) :
    BoxBound (state b) (adjust d (Return.multiplier b)) (Return.gauge U d hs) := by
  refine ⟨1729,by norm_num,fun r hr => h.eventually ?_⟩
  filter_upwards [box_bound h.increasing.tendsto_atTop h.field hα hB hh hs hr] with i hi
  unfold volume at hi
  simp only [state,spinUnit_adjust,Return.gauge,mul_pow]
  convert mul_le_mul_of_nonneg_left hi (sq_nonneg d.val) using 1 <;> ring

theorem control (h : Sparse b u P U) (ho : Return.Origin D P)
    (hs : Shape (profile P)) (hsmall : Tendsto (profile P) (𝓝[>] 0) atTop) (d : Spacing)
    (hbox : BoxBound (state b) (adjust d (Return.multiplier b)) (Return.gauge U d hs)) :
    Control (state b) (adjust d (Return.multiplier b)) (Return.gauge U d hs) := by
  have hp := sq_pos_of_pos d.property
  have hv := h.increasing.tendsto_atTop
  have hf (n : ℕ) : Active (state b n) := Active.band (b n)
  have ha {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
      (Return.gauge U d hs).rate t ≤ (Return.gauge U d hs).rate r :=
    mul_le_mul_of_nonneg_left (hs.envelope_anti hr hrt) hp.le
  refine ⟨hf,fun {_ _} => ha,
    fun {_ _} hr hrt => mul_le_mul_of_nonneg_left (hs.anti hr hrt) hp.le,
    fun {_} hr => mul_le_mul_of_nonneg_left (hs.le_envelope hr) hp.le,?_,?_,?_,
    fun {_} hr => (hs.continuous hr).const_mul _,?_,?_,row_bound hf hbox (fun {_ _} => ha)⟩
  · intro r hr
    simp only [Return.gauge]
    rw [mul_left_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (hs.factor4 hr) hp.le
  · refine tendsto_atTop.mpr fun t => ?_
    filter_upwards [self_mem_nhdsWithin,hsmall.eventually_ge_atTop (t / d.val^2)] with r hr ht
    exact (div_le_iff₀' hp).mp (ht.trans (hs.le_envelope hr))
  · intro t ht
    obtain ⟨r,hr,hrt,he⟩ := hs.record ht
    refine ⟨r,hr,hrt,fun {s} hs' hsr => ?_⟩
    simp only [Return.gauge]
    rw [mul_left_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (hs.record_le hr he hs' hsr) hp.le
  · intro r hr
    refine h.eventually ?_
    filter_upwards [lattice_edge hv h.field hs hr] with n hn i j hij
    simp only [link_adjust,Return.gauge]
    rw [mul_left_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left (hn i j hij) hp.le
  · intro x y hxy ε hε
    obtain ⟨δ,hδ,hn⟩ := lattice_near hv h.field ho hxy (div_pos hε hp)
    refine ⟨δ,hδ,h.eventually ?_⟩
    filter_upwards [hn] with n hn i j hi hj
    rw [link_adjust,Gauge.kernel]
    simp only [Return.gauge,← mul_sub,abs_mul,abs_of_pos hp]
    exact (lt_div_iff₀' hp).mp (hn i j hi hj)

theorem realize (hF : Family s F) (hα : 0 < α) (hB : 0 < B)
    (hh : History s E α B) (hu : E ∈ V.val) (hs : Shape (profile (F V)))
    (hsmall : Tendsto (profile (F V)) (𝓝[>] 0) atTop) (hS : IsRawField S) (d : Spacing) :
    ∃ (ν : Path) (z : UnitFn) (U : Tail),
      Realized ν S z (change d (F V)) U ∧ Control ν z (Return.gauge U d hs) ∧
      BoxBound ν z (Return.gauge U d hs) := by
  obtain ⟨b,u,U,h,hr⟩ := sparse hF hh hu
  have hb := adjusted_box h hα hB hr d hs
  have ht := control h (hF.origin V) hs hsmall d hb
  exact ⟨_,_,U,⟨ht.separated le_rfl,hS,h.limit hS d⟩,ht,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
