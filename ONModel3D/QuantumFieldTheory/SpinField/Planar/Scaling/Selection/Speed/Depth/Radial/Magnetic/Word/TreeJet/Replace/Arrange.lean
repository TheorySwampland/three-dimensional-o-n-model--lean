module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Separate

/-! Apply the disjoint-cube estimates before summing the labels in the response table. -/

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

include d in
theorem frame (hv : ∀ l, Allowed (u₁ l)) (hs : Spaced ε p) :
    Frame μ z₁ r₁ source₁ Y₁ D η :=
  ⟨fun l => d.leg _ (hv l) (a.item l).within,distance d hv hs⟩

local notation "b₁" => actual hν R b T B t i k w p
local notation "a₁" => Kernel.shifted (Entry.Family.read a) P (physical T B t i)
  (fun y => ∏ l, f (u₁ l) (y l))

include d in
theorem inner_pattern (hk : k < (Contact.form t).2.2 i+1) (hs : Spaced ε p)
    (hy : ∀ l, radius (p l) ≤ R.val/16) (hc : Cost C) (hC : 0 < C)
    (hn : n₀ ≤ n) :
    prediction (b₁ - a₁) n ≤ w.length * (C*η*D^w.length) := by
  have hv (l) : Allowed (u₁ l) := ⟨hk,by linarith only [hy l,h.small]⟩
  have he := frame a d hv hs
  have hr := Layout.wall_large d.fits i k
  rw [actual_eq hν,sample_eq (R := R) a P f]
  have hu := he.inner univ d.bound hc hC (by omega : 0 < n) (fun l => ?_) (fun l => ?_)
  · simpa only [Finset.card_univ,Fintype.card_fin] using hu
  · have h₁ := Layout.ratio d.fits d.base h.short h.sensor i k (p l) (w.label l)
    dsimp only [Entry.atom]
    omega
  · exact (Layout.inner_box d.fits d.base h.short h.sensor (hy l)).trans
      (Critical.Cut.box_subset (Nat.sub_le_sub_right hn 1))

include d in
theorem outer_pattern (hk : k < (Contact.form t).2.2 i+1) (hs : Spaced ε p)
    (hy : ∀ l, 1 < radius (p l)) (hm : ∀ l, radius (p l) ≤ 4)
    (hh : Test H K) (hx : DependsOn H (box n₀ : Set Site)) :
    |∫ σ, (b₁ - a₁) σ * H σ ∂μ.toMeasure| ≤ w.length * (η * (D^w.length * K)) := by
  have hv (l) : Allowed (u₁ l) := ⟨hk,hm l⟩
  have he := frame a d hv hs
  rw [actual_eq hν,sample_eq (R := R) a P f]
  simpa only [Finset.card_univ,Fintype.card_fin] using
    he.outer univ d.bound hν
      (fun l => Layout.outer_box d.fits d.base h.short h.sensor h.small (hy l)) hh hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
