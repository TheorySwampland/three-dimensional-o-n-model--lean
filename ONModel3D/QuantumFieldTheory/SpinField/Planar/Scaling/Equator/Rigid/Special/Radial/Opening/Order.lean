module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Limit
import Mathlib.Tactic.Linarith

/-! The same scalar reading at arbitrary positions in the open
slabs on the two sides of the slit. Each table uses an exact
integer placement between the planes, independent of its price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening

open Filter MeasureTheory StatisticalMechanics NonGaussian Critical Metric
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested_le)
open Axis.Purity.Insert (Grid Location physicalLimit)
open Axis.Purity.Insert.Rotation (turned)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Threshold (Fiber)
open Stiffness.Markov (lower upper)
open Thermal.Exclusion
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Positive.Cross.Plane (State embed)
open Thermal.Exclusion.Detection.Positive.Disk (project0 origin)
open Thermal.Exclusion.Detection.Positive.Disk.Cone (Realizes)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (atTime)
open Thermal.Exclusion.Detection.Mixing.Purify (recenter)
open Thermal.Exclusion.Wall (vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {s c a b : ℝ} {q : ℕ → ℕ} {y : Location} {Λ : Table →ₗ[ℝ] ℝ}
    {X : ℕ → Observable} {Y : ℕ → Wall.Observable}

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "R" => travel (translation hν hW g.tends)

def Reads (q : ℕ → ℕ) (X : ℕ → Observable) (Y : ℕ → Wall.Observable)
    (Λ : Table →ₗ[ℝ] ℝ) : Prop :=
  ∀ Z a, Tendsto (fun i => ∫ σ, X i σ * atTime (q i) (Y i) σ * g.read g.cell Z i σ ∂vacuum)
    U (𝓝 a) → Λ Z = a

def Shared (Λ : Table →ₗ[ℝ] ℝ) (y : Location) (a b : ℝ) (w x : H) : Prop :=
  ∃ π : ℕ → Location → Site, g.Follows π ∧ ∀ {ρ : ℝ} {Z : Table}, 0 < ρ →
    Z ∈ Clean (ball 0 ρ) → 16*ρ < a → 16*ρ < b →
    Λ (Table.place y Z) =
      (⟪R (0,-lateral y) w,g.op hW π (turned Z) a b (R (0,-lateral y) x)⟫_ℂ).re

variable {P : Fiber} {j : P.E → Hilbert hν (nested_le U hW) g.tends}
    (hj : Axis.Purity.Realizes (Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends) P j)
    {x w : P.E}

local notation "C" => Axis.Purity.frame hν hW g.tends hj

def Incoming (C₀ : Frame P (U : Filter ℕ)) (X : ℕ → Observable) (c : ℝ) (x : P.E) : Prop :=
  ∀ p : ℕ → ℕ, At g p c →
    (∀ᶠ i in U, IsBoundedObservable (X i) ∧ DependsOn (X i) (lower 2 (p i:ℤ))) ∧
    Tendsto (fun i => dist (Mixing.borel (p i) (X i)) (C₀.lift i x)) U (𝓝 0)

set_option maxHeartbeats 800000 in
theorem early (h : Reads g q X Y Λ) (hq : At g q s) (hc : 0 < c)
    (hx : Incoming g C X c x) (hY : ∀ i, DependsOn (Y i) (upper 2 0))
    (hw : Realizes C (fun i => project0 (Y i)) w)
    (hy : c < y 2) (hs : y 2 < s) :
    Shared g hW Λ y (s-y 2) (y 2-c) (j w) (j x) := by
  let a := s-y 2
  let b := y 2-c
  let p (i) := q i - (span t b i + span t a i)
  let m (i) := p i + span t b i
  have h₁ := span_at g (show 0 ≤ a from sub_nonneg.mpr hs.le)
  have h₂ := span_at g (show 0 ≤ b from sub_nonneg.mpr hy.le)
  have hlt : b+a < s := by unfold a b; linarith
  have hp : At g p c := by
    have hh := hq.sub (h₂.add h₁) hlt
    rwa [show s-(b+a) = c by unfold a b; ring] at hh
  have hm : At g m (y 2) := by
    have hh := hp.add h₂
    rwa [show c+b = y 2 by unfold b; ring] at hh
  have he : ∀ᶠ i in U, q i = p i + span t b i + span t a i := by
    filter_upwards [((h₂.add h₁).lt hq hlt).filter_mono g.large] with i hi
    unfold p
    omega
  obtain ⟨hX,hx'⟩ := hx p hp
  refine ⟨sites g m y,follows hm,?_⟩
  intro ρ Z hρ hZ ha hb
  rw [← translated g hW hm hρ hZ ha hb]
  refine h _ _ (Screen.lower_limit hν hW g.tends hj (q := q) (a := span t a)
    (b := span t b) (tame g hm hρ hZ ha hb) hx' hw ?_)
  filter_upwards [band g hm hρ hZ ha hb,hX,he] with i hi hx he
  obtain ⟨r,hr,hr₁,hr₂⟩ := hi
  have hl : m i + r ≤ q i := by unfold m; unfold a at he; omega
  exact ⟨hx.1,hx.2,g.bounded _ _ _,past_band (p := m i) (Z' := sampleAt g y Z i) hr hl,
    hY i,he,_,bounded g m y Z i,r,rfl,hr,hr₁.le,hr₂.le,rfl⟩

set_option maxHeartbeats 800000 in
theorem late (h : Reads g q X Y Λ) (hq : At g q s)
    (hX : ∀ᶠ i in U, IsBoundedObservable (X i) ∧ DependsOn (X i) (lower 2 (q i:ℤ)))
    (hY : ∀ i, DependsOn (Y i) (upper 2 0)) (hw : Realizes C (fun _ => origin) w)
    {B : ℕ → State →L[ℝ] State}
    (hB : ∀ᶠ i in U, ∀ F : Wall.Observable, DependsOn F (upper 2 1) →
      project0 (Y i * F) = B i (project0 F))
    (hx : Realizes C (fun i => (B i).adjoint (Screen.state (q i) (X i))) x)
    (hs : s < y 2) :
    Shared g hW Λ y a (y 2-s) (j w) (j x) := by
  let b := y 2-s
  let m i := q i + span t b i
  have hm : At g m (y 2) := by
    have hh := hq.add (span_at g (show 0 ≤ b from sub_nonneg.mpr hs.le))
    rwa [show s+b = y 2 by unfold b; ring] at hh
  refine ⟨sites g m y,follows hm,?_⟩
  intro ρ Z hρ hZ h₁ h₂
  rw [← translated g hW hm hρ hZ h₁ h₂]
  refine h _ _ (Screen.upper_limit hν hW g.tends hj (a := span t a) (b := span t b)
    (Y := Y) (tame g hm hρ hZ h₁ h₂) hw hx (sampleWall g y Z) ?_)
  filter_upwards [band g hm hρ hZ h₁ h₂,hX,hB] with i hi hx hb
  obtain ⟨r,hr,hr₁,hr₂⟩ := hi
  have hh : q i + r < m i := by unfold m; unfold b; omega
  have hd := future_band (Z := sampleWall g y Z i) hr hh
  exact ⟨hx.1,hx.2,hY i,hd,hb _ hd,_,bounded g m y Z i,r,rfl,hr,hr₁.le,hr₂.le,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening
end
