module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Housed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Center

/-! Bundle the physical single-leg conclusions needed for a template. A projected point can be used because the next angular update is exact. -/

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

variable {P}

set_option maxHeartbeats 1050000 in
theorem from_axis (ha : Allowed u) (hF : F.ratio.val = (B:ℝ))
    (he : (spacing T).val * width L = (Signal.step F j).val)
    (hc : Accurate R T ξ B (scene t) u)
    (ht : ξ * Geometry.unit B (scene t) u ≤ (Signal.step F j).val)
    (h : Entry.Context K₀ N R ρ b t j ε)
    (q : Entry.support K₀ U₀ ⊆ S₀) {G : Observable} {v : Entry.Output A U₀ → ℝ}
    (hg : Test G D) (hf : ∀ z, |v z| ≤ D)
    (hs : wallReading μ ((Entry.sample K₀ U₀ q).shifted P y₀ v -
      source hν R b T B t u) w₀ ≤ η)
    (hp : wallReading (freeCube w₀) ((Entry.sample K₀ U₀ q).shifted P y₀ v -
      source hν R b T B t u) w₀ ≤ η)
    (hx : predict w₀ (G ∘ StatisticalMechanics.shift (-y₀)) =
      predict w₀ (source hν R b T B t u)) :
    Leg μ (source hν R b T B t u) ((Entry.sample K₀ U₀ q).shifted P y₀ v) w₀ D η := by
  have hy := Layout.satellite hF he ha hc ht ρ b
  have hr := (h.schedule.leg u ha).room
  refine ⟨Entry.radius_pos y₀ hr hy,source_bounded,source_local _,
    ((Entry.sample K₀ U₀ q).value_test P hf).comp (StatisticalMechanics.continuous_shift _).measurable,
    housed P h.interior hr hy q _,fun σ => ?_,hs,hp⟩
  rw [← hx]
  exact (hg.comp (StatisticalMechanics.continuous_shift (-y₀)).measurable).mean
    (StatisticalMechanics.updateLaw betaChi (box (w₀-1)) σ).toMeasure

structure Data (h : Entry.Context K₀ N R ρ b t j ε)
    (hν : IsFreeBoundaryState betaChi μ) (P : Sensor A 0 L)
    (T : ℝ) (B : ℕ) (f : F₀) (D η : ℝ) : Prop where
  base : F.ratio.val = (B:ℝ)
  fits : Tree.Fits R T F.protect B (scene t)
  spread : 64*ρ.val ≤ ε
  estimate : ∀ u, Allowed u → ∃ ξ, Accurate R T ξ B (scene t) u ∧
    ξ * Geometry.unit B (scene t) u ≤ (Signal.step F j).val
  bound : 1 ≤ D
  error : 0 ≤ η
  leg : ∀ u, Allowed u → ∀ q : Entry.support K₀ (sensor m N ρ j (point b t j u)) ⊆ S₀,
    Leg μ (source hν R b T B t u)
      ((Entry.sample K₀ _ q).shifted P (siteAt R T B t u) (f u)) (largeWall ρ b T t u) D η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
