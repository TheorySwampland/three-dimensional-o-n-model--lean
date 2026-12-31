module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Project the near observable before estimating its scalar
product. A fixed far probe can now test arbitrarily small shells
without paying for the initial size of the polar reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Critical Filter MeasureTheory NonGaussian Real
open Axis.Purity.Insert (Grid Column)
open Stress.Fixed (Observable IsScalarProbe IsBoundedObservable prediction tendsto_radius_steps)
open Stress.Fixed.Gap (pairing)
open Stress.Fixed.Gap.Compact (ProductControl productControl)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open WallFilter.Average (act vector)
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {v d C η P : ℝ}

def mean (f : CubeAction → ℝ) : ℝ :=
  (Fintype.card CubeAction : ℝ)⁻¹ * ∑ ρ, f ρ

def Guard (u : Ultrafilter ℕ) (t : ℕ → ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : ℕ → Observable) (v C η : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → 2*d ≤ v → ∀ P : ℝ, ∀ V, Cost u t d P V → ∀ k : Fin 3,
    ∀ᶠ i in u, |mean (fun ρ => sign ρ k * pairing ν
      (act ρ (V i (ρ.1 k))) (Y i))| ≤ C * d^(2+η) * P

theorem wall_scale (hv : 0 < v) :
    Tendsto (fun i => (g.a i).val * wall t v i) atTop (𝓝 v) :=
  (g.mesh g.follows_cell hv.le).scale

def centered {X : ℕ → Observable} (hv : 0 < v) (hx : Priced ↑u (wall t v) X P) :
    Box u g.a where
  point := 0
  size := v
  bound := P
  center := fun _ => 0
  radius := wall t v
  read := X
  tracks := tendsto_const_nhds.congr fun i => by funext j; simp [Stress.position]
  scale := (wall_scale g hv).mono_left g.large
  steps := ((tendsto_radius_steps g.vanishing hv (p := wall t v)
    (wall_scale g hv)).eventually_ge_atTop 2).filter_mono g.large
  price := hx

theorem centered_placed {X : ℕ → Observable} (hv : 0 < v) (hx : Priced ↑u (wall t v) X P) :
    (centered g hv hx).placed = X := by
  funext i σ
  exact congrArg (X i) (funext fun j => by change σ (0+j) = σ j; rw [zero_add])

theorem testing (Y : Box u g.a) (hc : ProductControl ν C) (hC : 0 < C)
    (hv : 0 < v) (hsep : 10*(v+Y.size) < ‖Y.point‖)
    {X : ℕ → Observable} (hx : Priced ↑u (wall t v) X P) :
    ∀ᶠ i in u, |pairing ν (X i) (Y.placed i)| ≤ C^2 * (P * Y.bound) := by
  let Z := centered g hv hx
  have hh : Box.Apart ![Z,Y] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 10*(v+Y.size) < dist 0 Y.point
      rwa [dist_zero_left]
    · change 10*(Y.size+v) < dist Y.point 0
      rwa [dist_zero_right,add_comm]
    exact (hij rfl).elim
  have he := Box.scalar hh hc hC
  rw [← centered_placed g hv hx]
  simp only [Box.product,boxWord,Fin.prod_univ_two] at he
  exact he

theorem guard (K : Column g) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (Y : Box u g.a) (hY : ∀ᶠ i in u, IsScalarProbe (Y.placed i))
    (hv : 0 < v) (hsep : 10*(v+Y.size) < ‖Y.point‖) :
    ∃ C ≥ (0:ℝ), ∃ η > (0:ℝ), Guard u t ν Y.placed v C η := by
  obtain ⟨B,hB,η,hη,ht⟩ := available g K hP hv
  obtain ⟨D,hD,hd⟩ := productControl hν Current.bounded_twist
  have hn := Y.nonneg
  refine ⟨D^2*B*Y.bound,by positivity,η,hη,?_⟩
  intro d h₁ h₂ P V hV k
  have h := testing g Y hd hD hv hsep (ht d h₁ h₂ P V hV k)
  filter_upwards [h,hY,eventually_all.mpr hV] with i hi hy he
  rw [pairing_vector hν (fun j => (he j).1) hy] at hi
  exact hi.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
