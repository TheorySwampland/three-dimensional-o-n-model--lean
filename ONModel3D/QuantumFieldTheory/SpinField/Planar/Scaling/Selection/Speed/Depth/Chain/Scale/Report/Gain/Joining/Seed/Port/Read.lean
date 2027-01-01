module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Interior
import Mathlib.Tactic.Linarith

/-! Extend patterns by a fixed measurable exterior. The actual
window contains every inspected spin, so the extension leaves
the microscopic energy unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Shield.Lattice
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root
open Block (width tile region index)
open Recovery.Layer.Band.Tree (child combine)
variable {m L t R s : ℕ} {D : Layout m} {v j x : Site}

variable {A U : Type} [Nonempty A]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {q : Reference.Letters A} {κ δ : ℝ} {P : Sensor A 0 L}
    {W : Site → Word A m → ℝ}
    {a a' : D.State A U} {σ τ : Ω}
open Reflect.Trial (rung_centered shifted_spins)

variable {ρ : Shield.Layer.Sensor D}
    {g : Scene D L 0 t s (Shield.Lattice.axis 1 (width m • v)) ρ}

def restore (D : Layout m) (a : Draw D.region (D.State A U)) : Ω × D.State A U :=
  (fillRegion D.region (Stress.Fixed.exterior 0) a.1,a.2)

omit [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem restore_spin (g : Scene D L 0 t s (Shield.Lattice.axis 1 (width m • v)) ρ)
    (a : Draw D.region (D.State A U)) (x : Site)
    (hx : dist (Shield.Lattice.axis 1 (width m • v)) (loc m L 0 x) ≤ t/2) :
    ∃ h : x ∈ D.region, (restore D a).1 x = a.1 ⟨x,h⟩ := by
  have h : x ∈ D.region := g.inside _ (hx.trans (by
    unfold Shield.Lattice.reach
    linarith only [Nat.cast_nonneg (α := ℝ) t,Nat.cast_nonneg (α := ℝ) s]))
  exact ⟨h,dite_eq_left h⟩

theorem restore_energy (g : Scene D L 0 t s (Shield.Lattice.axis 1 (width m • v)) ρ)
    (hp : Reported ν q P κ δ) (ht : 6*(m+9) ≤ t) (x : Ω × D.State A U) :
    Reading.energy ν P W v (t/3) (D.input x.2) x.1 =
      Reading.energy ν P W v (t/3) (D.input x.2) (restore D (Sample.tape D.region x)).1 := by
  refine interior hp ht (D := D) (a := x.2) rfl ?_
  intro j hj
  exact ((restore_spin g (Sample.tape D.region x) j hj).choose_spec).symm

variable [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {μ : Weight D.region (D.State A U)} {X Y : Type} {f : D.State A U → X} {b : X → Y}
    {ε : ℝ}

set_option maxHeartbeats 600000 in
theorem read_price (hp : Reported ν q P κ δ) (ht : 6*(m+9) ≤ t)
    (hb : ∀ x y, (b ∘ f) x = (b ∘ f) y → Seed.read D.input v t x = Seed.read D.input v t y)
    (hc : Control D μ L t (width m • v) ε) :
    Posterior.Priced μ (.record (id ∘ f)) (.record (b ∘ f))
      (fun x => Reading.energy ν P W v (t/3) (D.input x.2) (restore D x).1) ε := by
  obtain ⟨r,ρ,g,hr⟩ := hc
  refine hr _ _ (recorded g hb) _ ?_
  intro x y h hxy
  refine interior hp ht (hb y.2 x.2 h.2).symm ?_
  intro j hj
  obtain ⟨hx,hx'⟩ := restore_spin g x j hj
  obtain ⟨_,hy'⟩ := restore_spin g y j hj
  exact hx'.trans ((hxy ⟨j,hx⟩ hj).trans hy'.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
