module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Partition.Seam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The difference of two nearby graphs is contained in a band over
the arc of changed directions. A spare radial margin gives the same
statement for the closure without assumptions on the ends of the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape

open Filter Metric Real Set
open scoped Topology

variable {a b α β c d r s t h B C K L ε : ℝ} {z : ℂ}

open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {f g u : C(Circle, ℝ)}

open Chart (fringe fringe_open)
open Corner.Partition (ChangesPair)

variable {S T : Set Circle}

theorem dist_ray (z : ℂ) (r : ℝ) :
    dist z (radius r • (direction z:ℂ)) = |radius (angle z)-radius r| := by
  have he : ‖z‖ • (direction z:ℂ) = z := by rw [Complex.real_smul]; exact norm_mul_direction z
  rw [radius_angle,dist_eq_norm]
  calc
    _ = ‖‖z‖ • (direction z:ℂ) - radius r • (direction z:ℂ)‖ := by rw [he]
    _ = _ := by rw [← sub_smul,norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs]

theorem band (hr : r ∈ Icc a b) (hh : 0 < h)
    (hf : Fits a b r (h • f)) (hg : Fits a b r (h • g)) (hB : ‖f‖ ≤ B) (hD : ‖g‖ ≤ B)
    (hC : 0 < C) (hc : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, |radius r - radius s| ≤ C * |r-s|)
    (hs : ∀ p, g p < f p → p ∈ S) :
    closure (region a b r (h • f) \ region a b r (h • g)) ⊆
      fringe (radius r) ((C*B+1)*h) S := by
  intro x hx
  obtain ⟨z,⟨hz,hn⟩,hd⟩ := Metric.mem_closure_iff.mp hx _ hh
  let p := direction z
  have h₁ : angle z < r+h*f p := hf.mem.mp hz
  have h₂ : r+h*g p ≤ angle z := not_lt.mp (mt hg.mem.mpr hn)
  have hp : g p < f p := lt_of_mul_lt_mul_left
    (lt_of_add_lt_add_left (h₂.trans_lt h₁)) hh.le
  have hu : |f p| ≤ B := (f.norm_coe_le_norm p).trans hB
  have hl : |g p| ≤ B := (g.norm_coe_le_norm p).trans hD
  have h₀ : |angle z - r| ≤ h*B := by
    rw [abs_le]
    constructor
    · linarith only [h₂,mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hh.le]
    · linarith only [h₁,mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hh.le]
  have hi : angle z ∈ Icc a b := ⟨(hg p).1.trans h₂,h₁.le.trans (hf p).2⟩
  refine ⟨p,hs _ hp,(dist_triangle x z _).trans_lt ?_⟩
  rw [show p = direction z from rfl,dist_ray]
  have hj := (hc _ hi _ hr).trans (mul_le_mul_of_nonneg_left h₀ hC.le)
  linarith only [hd,hj]

theorem fringe_union (r d : ℝ) (S T : Set Circle) :
    fringe r d (S ∪ T) ⊆ fringe r d S ∪ fringe r d T := by
  rintro z ⟨p,hp|hp,hz⟩
  · exact Or.inl ⟨p,hp,hz⟩
  · exact Or.inr ⟨p,hp,hz⟩

theorem Room.inside (w : Room a b α β) (hr : r ∈ Ioo α β) : r ∈ Icc a b :=
  ⟨(w.lower.trans hr.1).le,(hr.2.trans w.upper).le⟩

theorem Room.fit_base (w : Room a b α β) (f : C(Circle, ℝ)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ Ioo α β, Fits a b r (h • f) := by
  filter_upwards [w.fit f,self_mem_nhdsWithin] with h hf hh
  intro r hr
  simpa only [add_zero] using hf r hr 0 ⟨le_rfl,le_of_lt hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape
