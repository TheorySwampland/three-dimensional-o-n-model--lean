module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Length

/-! Each measured template column approximates the exact short input at every subsequent radius. -/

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

variable {P h} {f : Report A m N ρ b t j}
    (d : Data h hν P T B f D η)
    {d₀ : ℕ} {U : ℝ} (hb : (b.scheme (Contact.form t)).Bounded d₀ U)
include d hb

theorem column (hc : Cost C) (hC : 0 < C) (z : κ) (hn : n₀ ≤ n) :
    prediction ((Short.inner hν R b.unit b.base b.left n₀ z).val -
      inside h hk P T B z f) n ≤ loss d₀ U C D * η := by
  have hcov : Cut.Lattice.Covered R b.left n₀ := by
    intro z w l
    exact mem_box_norm.mpr ((Layout.local_upper (Layout.wall_large d.fits i k)
      ((w.val.property l).2.le.trans h.inner)).trans (by
        have hv : (8:ℝ) ≤ n₀ := by exact_mod_cast Layout.wall_large d.fits i k
        linarith only [hv]))
  obtain ⟨hl,hv⟩ := length_front hb hk z
  rw [inner_eq hν hcov,inside]
  have hD := d.bound
  have he := d.error
  refine le_trans (signed_prediction
    (fun w => actual_bounded hν R b T B i k w.val.val w.val.val.point)
    (fun w => (h.front hk z w).read.shifted_bounded P _ _) hv
    (show 0 ≤ (d₀:ℝ) * (C * η * D^d₀) by positivity) ?_) (le_of_eq ?_)
  · intro w
    have hu := inner_pattern (h.front hk z w) d hk (h.margin.inner z w)
      (fun l => (w.val.property l).2.le.trans h.inner) hc hC hn
    refine hu.trans (mul_le_mul (Nat.cast_le.mpr (hl w)) ?_ (by positivity) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (hl w)) (by positivity)
  unfold loss
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
