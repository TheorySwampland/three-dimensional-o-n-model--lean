module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.North

/-! Resolve a possible north-chart singularity by translating every
leg by the same vanishing vector. Distinct points remain distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Atlas (chart unit unit_pos change openDomain north north_norm)
open UniqueCFT.Kelvin (inv inv_inv)
variable {K : Kernel 2} {δ : ℝ} {n : ℕ} {l : Fin n → Fin 2}
  {x : Fin n → Point 2} {z w : Atlas.Space}

open Filter
open scoped Topology

theorem converges (h : (magneticExtension K).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (hx : Function.Injective x)
    {α : Type} {a : Filter α} {y : α → Fin n → Point 2}
    (ht : Tendsto y a (𝓝 x)) (hy : ∀ᶠ i in a, Function.Injective (y i)) :
    Tendsto (fun i => sphere K δ l (y i)) a (𝓝 (sphere K δ l x)) := by
  have hc := (h.smooth n (.inl ∘ l)).continuousOn
  rw [magneticExtension_spin] at hc
  have hh : Tendsto y a (𝓝[{x | Function.Injective x}] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hy⟩
  refine Tendsto.mul ?_ ((hc x hx).tendsto.comp hh)
  refine tendsto_finsetProd _ (fun j _ => ?_)
  exact ((Atlas.unit_smooth.continuous.tendsto _).comp (tendsto_pi_nhds.mp ht j)).rpow_const
    (Or.inl (unit_pos _).ne')

theorem through_north (h : (magneticExtension K).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : Function.Injective x) (hh : ∀ i, x i ∈ openDomain z w)
    (ht : ∀ i, x i ∈ openDomain z north) :
    sphere K δ l (change z w ∘ x) = sphere K δ l x := by
  have hu (i) : (change z w ∘ x) i ∈ openDomain w north := by
    change chart w (change z w (x i)) ≠ -north
    rw [Atlas.chart_change hz hw (hh i)]
    exact ht i
  rw [← north_eq h l hw (injective hz hw hx hh) hu,← north_eq h l hz hx ht]
  exact congrArg (sphere K δ l) (funext fun i => compose hz hw (hh i) north)

theorem translated (x : Point 2) : Tendsto (fun v : Point 2 => x + v) (𝓝[≠] 0) (𝓝 x) := by
  simpa only [add_zero,id_eq] using (tendsto_const_nhds (x := x)).add
    (show Tendsto id (𝓝[≠] (0 : Point 2)) (𝓝 0) from nhdsWithin_le_nhds)

theorem avoids (x : Point 2) (z : Atlas.Space) :
    ∀ᶠ v : Point 2 in 𝓝[≠] 0, x + v ∈ openDomain z north := by
  by_cases he : x ∈ openDomain z north
  · exact (translated x).eventually ((Atlas.domain_open _ _).eventually_mem he)
  filter_upwards [self_mem_nhdsWithin] with v hv
  intro h
  have hh : chart z (x+v) = chart z x := h.trans (not_ne_iff.mp he).symm
  exact hv (add_eq_left.mp (Atlas.chart_inj z hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end

/-! Prove the normalized magnetic reading is invariant under any
change between two usable stereographic charts. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Atlas (chart unit unit_pos change openDomain north north_norm)
open UniqueCFT.Kelvin (inv inv_inv)
variable {K : Kernel 2} {δ : ℝ} {n : ℕ} {l : Fin n → Fin 2}
  {x : Fin n → Point 2} {z w : Atlas.Space}

open Filter
open scoped Topology

theorem invariant (h : (magneticExtension K).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : Function.Injective x) (hh : ∀ i, x i ∈ openDomain z w) :
    sphere K δ l (change z w ∘ x) = sphere K δ l x := by
  let y := fun (v : Point 2) (i : Fin n) => x i + v
  let a := 𝓝[≠] (0 : Point 2)
  have hy (v) : Function.Injective (y v) := fun _ _ he => hx (add_right_cancel he)
  have hd : ∀ᶠ v in a, ∀ i, y v i ∈ openDomain z w :=
    eventually_all.mpr (fun i => (translated (x i)).eventually
      ((Atlas.domain_open z w).eventually_mem (hh i)))
  have ht : ∀ᶠ v in a, ∀ i, y v i ∈ openDomain z north :=
    eventually_all.mpr (fun i => avoids (x i) z)
  have ha : Tendsto y a (𝓝 x) := tendsto_pi_nhds.mpr fun i => translated (x i)
  have hb : Tendsto (fun v => change z w ∘ y v) a (𝓝 (change z w ∘ x)) :=
    tendsto_pi_nhds.mpr fun i =>
      (Atlas.change_smooth hz hw (hh i)).continuousAt.tendsto.comp (translated (x i))
  have hc := converges h l (injective hz hw hx hh) hb
    (hd.mono fun v hv => injective hz hw (hy v) hv)
  refine tendsto_nhds_unique_of_eventuallyEq hc (converges h l hx ha (.of_forall hy)) ?_
  filter_upwards [hd,ht] with v hv hv'
  exact through_north h l hz hw (hy v) hv hv'

theorem scalar (h : (magneticExtension K).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : Function.Injective x) (hh : ∀ i, x i ∈ openDomain z w) :
    (∏ i, (scale z w (x i)).val^δ) * K n l (change z w ∘ x) = K n l x := by
  have ht := invariant h l hz hw hx hh
  have hp : 0 < ∏ i, unit (x i)^(-δ) :=
    prod_pos fun i _ => Real.rpow_pos_of_pos (unit_pos _) _
  apply mul_left_cancel₀ hp.ne'
  rw [← mul_assoc,← prod_mul_distrib]
  have he (i) : unit (x i)^(-δ) * (scale z w (x i)).val^δ =
      unit ((change z w ∘ x) i)^(-δ) := by
    rw [Real.rpow_neg (unit_pos _).le,Real.rpow_neg (unit_pos _).le]
    change _ * (unit (x i) / unit (change z w (x i)))^δ = _
    rw [Real.div_rpow (unit_pos _).le (unit_pos _).le,div_eq_mul_inv,
      ← mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos (unit_pos _) _).ne',one_mul]
    rfl
  simp only [he]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
