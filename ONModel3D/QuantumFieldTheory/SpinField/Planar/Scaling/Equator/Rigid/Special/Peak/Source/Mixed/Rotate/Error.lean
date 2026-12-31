module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Rotate.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Cubic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A mixed word vanishes when its first insertion can be priced arbitrarily cheaply. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

theorem small_radius {z : Config 2 m} (hz : Function.Injective z) :
    ∃ r ∈ Ioc (0:ℝ) 1, Pairwise fun i j => 10*(r+r) < dist (z i) (z j) := by
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 10*(r+r) < dist (z i) (z j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ h' => (h' h).elim
    have he : 10*((0:ℝ)+0) < dist (z i) (z j) := by
      simpa only [add_zero,mul_zero] using dist_pos.mpr (hz.ne h)
    filter_upwards [((show Continuous (fun r : ℝ => 10*(r+r)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds] with r hr using fun _ => hr
  obtain ⟨r,hr,hh⟩ := (ht.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨r,hh,fun i j => hr i j⟩

theorem zero_cost (hν : IsFreeBoundaryState betaChi ν)
    {N : ℕ → ℕ} (hn : Tendsto N u atTop)
    {Y : ℕ → Fin (m+1) → Observable}
    (hc : ∀ r > (0:ℝ), ∀ η > (0:ℝ), Priced ↑u (fun j => ⌊r * N j⌋₊) (fun j => Y j 0) η)
    (hw : Walls u N Y)
    {z : Config 2 (m+1)} (hz : Function.Injective z)
    {p : ℕ → Fin (m+1) → Site}
    (hp : Tendsto (fun k => Stress.position (mesh (N k)) ∘ p k) u (𝓝 z)) :
    Tendsto (fun k => product ν Y k (p k)) u (𝓝 0) := by
  obtain ⟨G,hG⟩ := hw.reads hν Current.bounded_twist hn
  obtain ⟨r,hr,hsep⟩ := small_radius hz
  obtain ⟨C,hC,h⟩ := Reads.uniform_price hν Current.bounded_twist
  choose M hM hm using fun i : Fin m => hw i.succ r hr
  have hb (η : ℝ) (hη : 0 < η) : |G z| ≤ C^(m+1) * (η * ∏ i, M i) := by
    have he : ∀ i, Priced ↑u (fun j => ⌊r * N j⌋₊) (fun j => Y j i) (Fin.cons (α := fun _ : Fin (m+1) => ℝ) η M i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact hc r hr.1 η hη
      | succ i => simpa only [Fin.cons_succ] using hm i
    simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using
      h (r := fun _ => r) (M := Fin.cons (α := fun _ : Fin (m+1) => ℝ) η M) hG hn (fun _ => hr.1) hsep he
  have h₀ : |G z| ≤ 0 := by
    have hlim : Tendsto (fun η : ℝ => C^(m+1)*(η * ∏ i, M i)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul,mul_zero] using
        (((show Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
          (∏ i, M i)).const_mul (C^(m+1)))
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη => hb η hη)
  rw [← abs_nonpos_iff.mp h₀]
  exact hG.moving hz hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
end

/-! Apply the zero cost estimate on the exact nested mesh used by the mixed tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

open Stress.Fixed.Construction.Mesh.Root (CubeAction)

variable (K : Column g) (ρ : CubeAction)

def residual (i j : Fin 3) (k : ℕ) :=
  g.read g.cell (Rotate.error K ρ i j (size k)) (step k)

theorem residual_price (i j : Fin 3) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    Priced ↑(filter u) (fun k => ⌊r * terminal (t (step k))⌋₊) (residual K ρ i j) η := by
  let f := sampling g hr
  let Z := Rotate.error K ρ i j
  refine along (P := fun e n => IsBoundedObservable (g.read g.cell (Z e) n) ∧
    DependsOn (g.read g.cell (Z e) n) (box (f.radius n) : Set Site) ∧
    prediction (g.read g.cell (Z e) n) (f.radius n) ≤ η) ?_
  filter_upwards [Rotate.negligible K ρ i j hr (half_pos hη)] with e he
  have hs := f.inside (hν := hν) he.1
  have hp := he.2 f _ (half_pos hη)
  filter_upwards [hs.filter_mono g.large,hp.filter_mono g.large] with n hn hn'
  exact ⟨g.bounded _ _ _,hn,hn'.trans_eq (add_halves η)⟩

def corrected (X : ℕ → Observable) (v : Fin m → Symbol) (i j : Fin 3) (k : ℕ) : Fin (m+1) → Observable :=
  Fin.cons (residual K ρ i j k) (slots ν t X v (step k))

theorem correction (hx : Scalar u t X) (v : Fin m → Symbol) (i j : Fin 3)
    {z : Config 2 (m+1)} (hz : Function.Injective z)
    {p : ℕ → Fin (m+1) → Site}
    (hp : Tendsto (fun k => Stress.position (mesh (terminal (t (step k)))) ∘ p k)
      (filter u) (𝓝 z)) :
    Tendsto (fun k => product ν (corrected K ρ X v i j) k (p k)) (filter u) (𝓝 0) := by
  have hn : Tendsto (terminal ∘ t ∘ step) (filter u) atTop :=
    tendsto_terminal.comp (g.tends.comp step_limit)
  refine zero_cost hν hn (Y := corrected K ρ X v i j) (fun _ hr _ hη => residual_price K ρ i j hr hη) ?_ hz hp
  intro a r hr
  cases a using Fin.cases with
  | zero => exact ⟨1,one_pos,residual_price K ρ i j hr.1 one_pos⟩
  | succ a =>
    simpa only [corrected,list,Fin.cons_succ] using walls K hx v i j a.succ r hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
