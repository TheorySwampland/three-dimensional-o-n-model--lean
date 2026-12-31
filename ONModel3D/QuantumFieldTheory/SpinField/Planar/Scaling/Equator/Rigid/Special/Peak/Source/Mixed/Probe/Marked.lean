module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Group
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Test the exterior measurement with one magnetic leg at a time.
The axial unit cancels in the mesh limit, also in the presence of a stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction renaming scaled → scaledTemplate
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

open Selection.Network.Mobius.Table (monic sample sample_add sample_smul sample_zero sample_push
  place Clean clean_induction word)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {n : ℕ} {y : Point 2} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {ξ τ : ℕ → Point 2 → Site} {U : Set (Point 2)} {Δ : ℝ}

open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Network.Eliminate.Origin.Cap

variable {r : ℝ}

open Traction (Input Carrier View Mark tensorAt beyond)
open Thermal.Exclusion.Detection.Mixing.Purify (constant constant_price bounded_constant)

variable (K : Column g) (v : Fin m → Symbol)
    {Λ : Selection.Network.Mobius.Table →ₗ[ℝ] ℝ}

open Traction (Free₀ array seed)
open Selection.Network.Mobius.Table (sample_mul push_X)

def single (l : Fin 2) : Fin 1 → Mark := Fin.cons (.inl l) Fin.elim0

def pin (x : Point 2) : Config 2 1 := Fin.cons x 0

def addSite (g : Grid hν u t) (p : ℕ → Fin m → Site) (x : Point 2)
    (i : ℕ) : Fin (m+1) → Site := Fin.cons (g.cell i x) (p i)

theorem addSite_limit {x : Point 2} (hp : approaches u t p z) :
    approaches u t (addSite g p x) (Fin.cons x z) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => simpa only [Function.comp_apply, addSite, Fin.cons_zero] using cell_limit g x
  | succ i => simpa only [Function.comp_apply, addSite, Fin.cons_succ] using tendsto_pi_nhds.mp hp i

variable {K v} {x : Point 2} (h : Outside K X v p r Λ)

private theorem marked_reading (K : Column g) (e : ℝ) (a : Fin 2) (x : Point 2) (i : ℕ)
    (σ : SpinConfiguration 2) :
    g.read g.cell (place x (seed K.Δ K.table e (.inl a))) i σ =
      calibration g i * magnetic ν (t i) a
        (QFTInfra.LatticeMaximalCorrelation.translate (g.cell i x) σ) := by
  have hm := grid_monomial g g.cell ![a] ![x] i σ
  simpa [monic,seed,place,push_X] using hm

include h

theorem Outside.spin (A : Table u ν t X) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hp : approaches u t p z) (l : Fin 2) (hz : Function.Injective (Fin.cons x z))
    (hw : x ∈ beyond r) :
    A.H _ (Fin.cons (some l) v) (Fin.cons x z) =
      Traction.mean Λ K.Δ K.table (single l) (pin x) := by
  have hf : Free₀ r (pin x) := by
    refine ⟨fun i j _ => by omega,?_⟩
    intro i
    fin_cases i
    exact hw
  have ha := (A.read (Fin.cons (some l) v)).moving (x := addSite g p x) hz
    (addSite_limit hp)
  have hm := (((calibration_limit g hP K.scales).mono_left g.large).mul ha).comp step_limit
  rw [one_mul] at hm
  refine tendsto_nhds_unique hm ((h.joint hf (single l)).congr fun k => ?_)
  simp only [Function.comp_apply,array,single,pin,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  rw [observe,Gap.pairing,product,Transfer.productWord,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [marked_reading,Transfer.group,Fin.prod_univ_succ,slots,slot,addSite,
    Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem Outside.spin_tensor (A : Table u ν t X) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) (hp : approaches u t p z) (l : Fin 2)
    (hz : Function.Injective (Fin.cons y (Fin.cons x z)))
    (hw : Free₀ r (Fin.cons y (pin x))) :
    field K hx (Fin.cons (some l) v) (Fin.cons x z) y =
      tensorAt Λ K.Δ K.table (single l) (pin x) y := by
  ext i j
  have he := placed_limit K hx (Fin.cons (some l) v) A hP
    (addSite_limit (g := g) (x := x) hp) hz i j
  have hc := ((calibration_limit g hP K.scales).mono_left g.large).comp (step_limit (u := u))
  have hm := hc.mul he
  rw [one_mul] at hm
  refine tendsto_nhds_unique hm
    ((h.joint hw (Fin.cons (.inr (i,j)) (single l))).congr fun k => ?_)
  simp only [Function.comp_apply,array,single,pin,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  rw [observe,observe,Gap.pairing,Gap.pairing,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hp (T S : Selection.Network.Mobius.Table) (i) :
      g.read g.cell (T*S) i = g.read g.cell T i * g.read g.cell S i := sample_mul _ _
  simp only [hp,Pi.mul_apply,marked_reading,Transfer.group,Fin.prod_univ_succ,slots,
    addSite,Fin.cons_zero,Fin.cons_succ]
  change (_ * (calibration g (step k) * _)) * _ = _
  simp only [seed,slot]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
