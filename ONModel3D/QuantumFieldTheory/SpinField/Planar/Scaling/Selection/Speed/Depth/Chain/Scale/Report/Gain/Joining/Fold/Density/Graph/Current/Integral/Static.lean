module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Shift

/-! At a common static origin the rolled sum is the physical contour. The order of the time steps is fixed by transporting the old column first and the relative shell second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)
open Time (Margin)
open Term (Address budget)
open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100

open Network.Flow.Joint.Change (solution)
open Meet.Resolvent (Sequence)
open PowerSeries (coeff)
variable {κ ι X : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {α u : Wide} {δ θ γ ρ ε : ℝ}
    {l : Filter ℕ} {w J : ℕ → ℝ} {d : ℕ → X}
    {p q : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {U : Family ℕ X (X →L[ℝ] (ι → ℝ))}
    {f : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] (ι → ℝ))}
    {m : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ))}
    {K : Table.Map F.Tone → Address ι → ℝ} {T : Term.Sample X (Address ι)} {D : Hulled → Prop}

local notation "z₀" => F.slice o α.width
local notation "z₁" => F.slice o u.width
local notation "I₀" => F.widen α.val u.val
local notation "T₀" => atTable f z₁ p
local notation "M₀" => Series.identity ℕ X (Fin r → ℝ) + atTable m z₁ p

open Chart.Phase (along)
open Density.Graph.Exterior (orbit)
variable [Nonempty κ] (c : Rate F δ γ) {h : Margin F δ}
    {W : Table.Map F.Tone → Table.Map (Address ι)}

def originMap (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : F.Solvable ι N r o V) (α u : Wide) (ρ : ℝ) (z : Table.Map F.Tone) :=
  orbit X ρ (1+(B.equationAt u).period (F.widen α.val u.val z))
    (solution B u (F.widen α.val u.val z))

theorem static (data : B.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) (hc : Compatible B α u h K)
    (hW : ∀ z b, W z b = (budget ι F D).fee c.ε b * K z b) :
    ∀ᶠ z in 𝓝 (F.slice o α.width),
      (kernel c X ι (W z)).comp (originMap X B α u c.ρ z) =
        Exterior.contour X B α u γ (Term.value h B α u θ) z := by
  let M := fun z => 1+(B.equationAt u).period (F.widen α.val u.val z)
  have hp := (B.equationAt u).period_analytic.comp_of_eq
    ((F.widen α.val u.val).analyticAt _) (F.slice_widen B.steady α u hα)
  have hm : Tendsto M (𝓝 (F.slice o α.width)) (𝓝 1) := by
    have h₀ := hp.continuousAt.tendsto.const_add (1 : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ))
    rw [Function.comp_apply,F.slice_widen B.steady α u hα,data.period_zero,add_zero] at h₀
    exact h₀
  have hγ : γ ∈ Set.Ioc (0:ℝ) 1 := ⟨c.out.1,c.out.2.le⟩
  have hρ : c.ρ ∈ Set.Ioc (0:ℝ) 1 := ⟨c.interval.1,c.interval.2.le⟩
  filter_upwards [compatible (γ := γ) hc,
    (Flow.Slot.put_limit o α).eventually (Term.value_sum h data hα ht),
    hm.eventually (Resolve.valid (X := X) c.out),hm.eventually (Resolve.valid (X := X) c.interval)]
    with z hz hs h₁ h₂
  simp only [Exterior.contour,Boundary.phase_put]
  rw [Boundary.phase_put] at hs
  refine ContinuousLinearMap.ext fun r =>
    Exterior.both_ext (matched c _ _) (Exterior.roll_matched hγ ..) fun a => ?_
  rw [ContinuousLinearMap.comp_apply,Touch.Halo.orbit_at hγ h₁.1 h₁.2.1 h₁.2.2]
  refine ContinuousLinearMap.ext fun y => Table.ext fun p => ?_
  refine (kernel_entry c _ _ y a p).unique
    (((hs (along (M z) a (r y)) p).mul_left (γ^a.natAbs)).congr_fun fun j => ?_)
  refine (point c D a j p _ _ y (fun i => K z (a,j,p,i))
    (solution B u (F.widen α.val u.val z) (along (M z) j (along (M z) a (r y))))
    (fun i => hW _ _) ?_).trans (hz a j p _)
  intro i
  rw [originMap,Touch.Halo.orbit_at hρ h₂.1 h₂.2.1 h₂.2.2,
    Touch.Inverse.along_add h₂.1]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
