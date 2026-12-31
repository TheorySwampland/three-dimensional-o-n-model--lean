module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Monomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Group
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! At any fixed wall surrounding the points, the whole product
has a finite prediction bound. Its scale may differ from the
individual walls and from the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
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

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℕ → ℝ)
    (X : ℕ → Observable) (v : Fin m → Symbol) (p : ℕ → Fin m → Site)

def pack (i : ℕ) := Transfer.group (slots ν t X v i) (p i) Finset.univ

variable {ν t X p}

theorem small (hz : Function.Injective z) (_hr : 0 < r) (h : ∀ i, ‖z i‖ < r) :
    ∃ b ∈ Ioc (0:ℝ) 1, (∀ i, ‖z i‖ + 4*b < r) ∧
      Pairwise fun i j => 10*(b + b) < dist (z i) (z j) := by
  have h₁ : ∀ᶠ b : ℝ in 𝓝 0, ∀ i, ‖z i‖ + 4*b < r := by
    refine eventually_all.mpr fun i => ?_
    exact (show Continuous (fun b : ℝ => ‖z i‖ + 4*b) by fun_prop).tendsto 0
      |>.eventually_lt_const (by simpa using h i)
  have h₂ : ∀ᶠ b : ℝ in 𝓝 0, ∀ i j, i ≠ j → 10*(b+b) < dist (z i) (z j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact .of_forall fun _ hn => (hn he).elim
    have hh := dist_pos.mpr (hz.ne he)
    have hd := (show Continuous (fun b : ℝ => 10*(b+b)) by fun_prop).tendsto 0
    exact (hd.eventually_lt_const (by simpa using hh : 10*((0:ℝ)+0) < dist (z i) (z j))).mono
      fun _ h _ => h
  obtain ⟨n,hn,hn'⟩ := (fraction_limit.eventually (h₁.and h₂)).exists
  exact ⟨fraction n,fraction_mem n,hn,fun i j => hn' i j⟩

theorem pack_price (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hx : Scalar u t X) (hp : approaches u t p z)
    (hz : Function.Injective z) (hr : 0 < r) (h : ∀ i, ‖z i‖ < r) :
    ∃ A > 0, Priced ↑u (fun i => ⌊r * terminal (t i)⌋₊) (pack ν t X v p) A := by
  obtain ⟨b,hb,hfit,hsep⟩ := small hz hr h
  obtain ⟨C,hC,hc⟩ := WallGate.cost_inner Current.bounded_twist
  obtain ⟨β,_,D,hD,hd⟩ := magnetic_price (u := u) hν
  obtain ⟨B,hB,hb'⟩ := hx.price
  let M (i) := cost B D β b (v i)
  have hw (i) : 0 < M i ∧ Priced ↑u (fun n => ⌊b * terminal (t n)⌋₊)
      (fun n => slots ν t X v n i) (M i) := by
    simp only [M,slots]
    cases v i with
    | none => exact ⟨div_pos hB (pow_pos hb.1 3),hb' _ hb.1⟩
    | some k => exact ⟨mul_pos hD (Real.rpow_pos_of_pos hb.1 _),hd ht k _ hb⟩
  have hn := tendsto_terminal.comp ht
  let a := mesh ∘ terminal ∘ t
  let Z (i : Fin m) : Box u a :=
    { point := z i
      size := b
      bound := M i
      center := fun n => p n i
      radius := fun n => ⌊b * terminal (t n)⌋₊
      read := fun n => slots ν t X v n i
      tracks := tendsto_pi_nhds.mp hp i
      scale := (Gap.PointSource.fraction_limit tendsto_id hb.1).comp hn
      steps := ((Gap.fraction_grows tendsto_id hb.1).comp hn).eventually_ge_atTop 2
      price := (hw i).2 }
  exact ⟨_,mul_pos (pow_pos hC m) (Finset.prod_pos fun i _ => (hw i).1),
    Traction.Remote.Box.outer (Z := Z) hsep hc hC (mesh_vanishing.comp hn)
      ((Gap.PointSource.fraction_limit tendsto_id hr).comp hn)
      (((Gap.fraction_grows tendsto_id hr).comp hn).eventually_gt_atTop 0) hfit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
