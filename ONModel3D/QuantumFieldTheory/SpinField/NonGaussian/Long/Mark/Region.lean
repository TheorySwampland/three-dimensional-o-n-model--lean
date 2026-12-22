module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Ahead

/-! Every small tile meeting a cone shell and a fixed enlargement of that tile remain untouched. The replacement endpoints are confined to a neighborhood of the original endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}
variable {c : ℝ}

open Bridge Bridge.Prediction Threshold
open Relative (points block duration duration_pos)
open Relative.Probe (frame points_in lifted_points)
open NearLeg (width width_pos)
open Local (corner mem_block tile_near)
open scoped Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℕ}
    {Λ : Finset Site} {q r : ↥Λ → ℝ} {a d g : ↥Λ} {ρ M : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

def panel (p : Layer) (Λ : Finset Site) := observedSites Λ (frame p.anchor p.s.v)
def close (p : Layer) (Λ : Finset Site) (t : ℕ) (b : Site) :=
  (p.panel Λ).filter fun z => dist z.val b ≤ 4*p.size t

def shell (p : Layer) (Λ : Finset Site) (c : ℝ) (t : ℕ) (ω : Table) (b : Site) :=
  Finset.univ.filter fun z : ↥Λ => p.cone c t ω b z.val

theorem in_shell : g ∈ p.shell Λ c t ω b ↔ p.cone c t ω b g.val := by
  simp only [shell,Finset.mem_filter,Finset.mem_univ,true_and]

theorem in_panel : g ∈ p.panel Λ ↔ g.val ∈ frame p.anchor p.s.v := mem_observedSites ..

theorem in_close : g ∈ p.close Λ t b ↔ g ∈ p.panel Λ ∧ dist g.val b ≤ 4*p.size t :=
  Finset.mem_filter

theorem near.panel (hn : p.near j b) : b ∈ frame p.anchor p.s.v := by
  apply Relative.Probe.frame_inside
  refine Local.inside_region (((inside_cell p.s.v p.anchor).symm.trans hn).mono ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_two,← size_zero]
  linarith only [p.size_le j,p.size_pos 0]

theorem margin_size (hu : u ≤ p.index t) (h : 16*(B:ℝ) ≤ c*2^u) :
    16 * (↑(B*2^(p.index t-u):ℕ):ℝ) ≤ c*p.size t := by
  have he : p.size t = 2^u * (2:ℝ)^(p.index t-u) := by
    rw [size,← pow_add,Nat.add_sub_of_le hu]
  rw [he,← mul_assoc,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem cone.halo (he : p.cone c t ω b y) (hc' : c ≤ 1) (hb : p.near j b)
    (hu : u ≤ p.index t) (hr : 16*(B:ℝ) ≤ c*2^u)
    (hz : z ∈ region y (B*2^(p.index t-u))) :
    z ∈ frame p.anchor p.s.v ∧ p.size t ≤ 4*dist z b ∧ dist z b ≤ 3*p.size t ∧
      16 * dist z y ≤ c*p.size t := by
  have hw := site_inside.mp (Local.near hz)
  have hi := (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 16)).trans
    (margin_size hu hr)
  obtain ⟨h₁,h₂,_⟩ := he.margin hc' hi
  exact ⟨he.in_frame hc' hi hb,h₁,h₂,hi⟩

theorem tile_region (hB : 1 ≤ B) (h : tile u z = tile u y) :
    z ∈ region y (B*2^u) := by
  rw [mem_region,Critical.mem_box_norm,← dist_eq_norm,Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
  exact (tile_near h).le.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hB))

theorem cone.tile (he : p.cone c t ω d.val y) (hc' : c ≤ 1) (hb : p.near j d.val)
    (hu : u ≤ p.index t) (hr : 16*(B:ℝ) ≤ c*2^u) (hB : 1 ≤ B)
    (hz : Height.tile (p.index t-u) g.val = Height.tile (p.index t-u) y) :
    g ∈ p.close Λ t d.val ∧ (2:ℝ)^(p.index t-u) ≤ dist d.val g.val := by
  obtain ⟨hh,h₁,h₂,_⟩ := he.halo hc' hb hu hr (tile_region hB hz)
  have hv := (margin_size hu hr).trans (mul_le_of_le_one_left (p.size_pos t).le hc')
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_two] at hv
  have hp : (2:ℝ)^(p.index t-u) ≤ B * (2:ℝ)^(p.index t-u) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hB)
  rw [dist_comm d.val]
  exact ⟨in_close.mpr ⟨in_panel.mpr hh,by linarith only [h₂,p.size_pos t]⟩,
    by linarith only [hv,h₁,hp,p.size_pos t]⟩

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
