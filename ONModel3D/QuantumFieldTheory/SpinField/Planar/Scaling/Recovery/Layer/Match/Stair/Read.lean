module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Profile

/-! The ideal local sensor and the actual update of a finite fine
word. Both rules use the same tests and the same probability table.
Only the update uses the auxiliary windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width center tile)
open Band.Tree (combine)
open Letter (Sensor Word)
open Normalize (Slot)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I J A D : Type} [Fintype A] {T : (I → ℝ) → Law A}
  {o : Site} {l m : ℕ} {ν : State}

def sensor (ν : State) (o : Site) (l : ℕ) (f : I → RealTest) (j : I → Fin 2)
    (T : (I → ℝ) → Law A) (h : ∀ a, Continuous fun u => (T u).mass a) : Sensor A o l where
  read σ i := T (readings ν o l f j i σ)
  measurable i a := ((h a).comp (continuous_readings ν o l f j i)).measurable
  support i a σ τ he := by
    refine congrArg (fun x => (T x).mass a) (show readings ν o l f j i σ =
      readings ν o l f j i τ from ?_)
    funext d
    exact (VectorTest.magnetic (box l) (window ν l (f d))).support (j d)
      (fun x hx => he _ ((mem_move (center o l i) x).mpr hx))

def coefficient (m : ℕ) (f : I → RealTest) (g : J → RealTest) (d : Slot I J) :=
  stencil m (bundle f g d)

def update [Fintype I] [Fintype J] (m : ℕ) (H : Fin 2 → D → ℝ) (z : ℝ)
    (f : I → RealTest) (j : I → Fin 2) (T : (I → ℝ) → Law A) (g : J → RealTest)
    (t : ℝ) : Site → Word D m → Law A :=
  Draw.step m H z (coefficient m f g) (color J j) (Normalize.table J t T)

def coarse (ν : State) (o : Site) (l m : ℕ) (z : ℝ) (f : I → RealTest)
    (g : J → RealTest) (j : I → Fin 2) (i : Site) (σ : Ω) : Slot I J → ℝ :=
  fun d => Draw.target o l m (flat ν l) z (coefficient m f g d) (color J j d) i σ

theorem continuous_coarse (ν : State) (o : Site) (l m : ℕ) (z : ℝ) (f : I → RealTest)
    (g : J → RealTest) (j : I → Fin 2) (i : Site) :
    Continuous (coarse ν o l m z f g j i) :=
  continuous_pi fun _ => Draw.continuous_target ..

theorem weights [Fintype I] [Fintype J] (f : I → RealTest) (g : J → RealTest) :
    ∃ W : ℝ, ∀ m : ℕ, ∀ d k, k ∈ box m →
      |coefficient m f g d k| ≤ W/(width m:ℝ)^3 := by
  obtain ⟨W,_,hW⟩ := bound (bundle f g)
  refine ⟨W,fun m d k hk => ?_⟩
  rw [coefficient,stencil,abs_div,abs_of_nonneg (by positivity : 0 ≤ (width m:ℝ)^3)]
  exact div_le_div_of_nonneg_right (hW d m k hk) (by positivity)

def Accurate [Fintype J] (ν π : State) (o : Site) (l : ℕ) (g : J → RealTest)
    (i : Site) (t : ℝ) : Prop :=
  (∫ σ, (Energy.measure (probe ν o l g i) σ-1)^2 ∂π.toMeasure) ≤ (t^2)^2

structure Marked [Fintype D] (ν : State) (ψ : RealTest) (e freq δ : ℝ)
    (P : Sensor D o l) (H : Fin 2 → D → ℝ) (F : Fin 2 → Ω → ℝ) : Prop where
  symmetry : VectorTest (box l) F
  marker : Draw.Marker P H F
  near : (∫ σ, |F 0 σ - e * Real.sin (freq * magnetic (box l)
    (window ν l ψ) 0 σ)| ∂ν.toMeasure) ≤ δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
