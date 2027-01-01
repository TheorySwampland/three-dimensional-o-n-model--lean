module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Outer

/-! The accuracy witnesses for two slots may be chosen independently. Their common template scale provides the same larger tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

open Reference Network
open Network.Flow.Mark (Book)
open Network.Diagram (Chain)
open Layout (point sensor largeWall siteAt physical)
open Magnetic.Word.Geometry (Allowed scene Accurate Spaced)
open QFTInfra.Foundation (Point radius)
open Recovery.Letter (Sensor)
open Mesh.Root.Block (width)
variable {A κ : Type} [Fintype A] {m j N L B k : ℕ}
    {K₀ : Channel (width m) A} {F : Flow.Frame κ} {t : F.Tone} {b : Book κ}
    {R ρ : Spacing} {T ε ξ : ℝ} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {hν : IsFreeBoundaryState betaChi μ}
local notation "R₀" => sensor m N ρ j
local notation "S₀" => box (Survey.extentBox m j)
local notation "n₀" => Cut.Lattice.wall R T B (scene t) i k

variable (h : Entry.Context K₀ N R ρ b t j ε)
    (hk : k < (Contact.form t).2.2 i+1)
    (P : Sensor A 0 L)

local notation "F₀" => Report A m N ρ b t j

open Magnetic.Word.Geometry (site)
open Layout (diameter)
local notation "U₀" => R₀ (point b t j u)
local notation "w₀" => largeWall ρ b T t u
local notation "y₀" => siteAt R T B t u

variable {w : Pattern} {p : Fin w.length → Point 2}
    {s : Set Site} {c₀ : ℕ}
    {P h} (a : Entry.Family K₀ j c₀ (box (Survey.extentBox m j)) s (Entry.template m N ρ b t j i k w p))
    {f : Report A m N ρ b t j}
local notation "u₁" => Entry.atom t i k w p
local notation "y₁" => fun l => siteAt R T B t (u₁ l)
local notation "z₁" => fun l => (y₁ l) - physical T B t i
local notation "r₁" => fun l => largeWall ρ b T t (u₁ l)
local notation "source₁" => fun l => source hν R b T B t (u₁ l)

local notation "Y₁" => fun l => Kernel.shifted (Entry.sample K₀ _ (Entry.Single.within (Entry.Family.item a l))) P (y₁ l) (f (u₁ l))
variable (d : Data h hν P T B f D η)

theorem separate {x y : Site} {r s : ℕ} {z : Site}
    (h : 16 * ((r:ℝ) + s) < dist x y) :
    Disjoint (StatisticalMechanics.move (x-z) (box r)) (StatisticalMechanics.move (y-z) (box s)) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  rw [Mesh.Root.Block.mem_move_box,← dist_eq_norm] at hp hq
  have h₁ := dist_triangle (x-z) p (y-z)
  rw [dist_sub_right,dist_comm (x-z) p] at h₁
  linarith only [h,h₁,hp,hq,Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) s]

include d in
theorem precise (hu : Allowed u) :
    let v := (Signal.step F j).val / Geometry.unit B (scene t) u
    Accurate R T v B (scene t) u ∧ v * Geometry.unit B (scene t) u ≤ (Signal.step F j).val := by
  have hp := Geometry.unit_pos (Nat.cast_pos.mpr d.fits.pos) (scene t) u
  obtain ⟨e,h₁,h₂⟩ := d.estimate u hu
  intro v
  have he : e ≤ v := (le_div_iff₀ hp).mpr h₂
  have h₃ := mul_le_mul_of_nonneg_right he hp.le
  refine ⟨⟨h₁.ambient.trans h₃,h₁.upper,h₁.error.trans h₃,h₁.point.trans ?_⟩,?_⟩
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (by norm_num)
  exact (div_mul_cancel₀ _ hp.ne').le

include d in
theorem distance (hv : ∀ l, Allowed (u₁ l)) (hs : Spaced ε p)
    (l e : Fin w.length) (hne : l ≠ e) :
    Disjoint (tile z₁ r₁ l) (tile z₁ r₁ e) := by
  obtain ⟨h₁,h₂⟩ := precise d (hv l)
  obtain ⟨h₃,h₄⟩ := precise d (hv e)
  have hu := Geometry.apart_points F.ratio.property (scene t) i k (hs l e hne)
    (w.label l) (w.label e)
  exact separate (Layout.satellite_apart d.base h.short d.spread
    (h.schedule.leg _ (hv l)).room (h.schedule.leg _ (hv e)).room
    (hv l) (hv e) hu h₁ h₃ h₂ h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
