module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Apply

/-!
# The passive rotation charge on a magnetic pair

Split a common cutoff into two local cutoffs. At either point a linear
velocity is the sum of a centered rotation and a constant translation.
The two selected lattice representatives can use different radii.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tower
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p t : ℝ}
    {n : ℕ → ℕ} {m k : ℕ} {ι : Type} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {κ : Fin 3 × Fin 3 → ι}
    {θ : ι → ι} {i : ι} {V : Point 2 → Point 2} {g : Point 2 → ℝ}
    {A : Point 2 → Tensor} {y : Config 2 m}

variable {u v w : Point 2}

private theorem generator (hV : ContDiff ℝ ∞ V)
    (hv : ∀ r : ℝ, 0 < r → ∀ x, V (r • x) = r • V x) (x : Point 2) :
    fderiv ℝ V 0 x = V x := by
  have h₀ : V 0 = 0 := by
    have he := hv 2 (by norm_num) 0
    rw [smul_zero,two_smul] at he
    exact (left_eq_add.mp he)
  have hlin (y : Point 2) : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const y
  have h₁ : HasDerivWithinAt (fun t : ℝ => V (t • x)) (V x) (Set.Ioi 0) 0 :=
    (hlin (V x)).hasDerivWithinAt.congr (fun t ht => hv t ht x) (by rw [zero_smul,zero_smul,h₀])
  have h₂ := ((hV.differentiable (by simp) ((0:ℝ) • x)).hasFDerivAt.comp_hasDerivAt 0
    (hlin x)).hasDerivWithinAt (s := Set.Ioi 0)
  rw [zero_smul] at h₂
  exact (uniqueDiffWithinAt_Ioi 0).eq_deriv _ h₂ h₁

theorem rigid_leg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hσ : ∀ a, (Y (σ a)).X = (PointSource.spin z n a).X)
    (hθ : ∀ a j, (Y (θ a)).X j = Tower.flip ((Y a).X j))
    (hd : ∀ a, (Y (κ a)).Degree 3)
    (hi : ∀ a, (Y (κ a)).Invisible ν (magneticTests z)) (he : Charge.Empty H κ)
    (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ r : ℝ, 0 < r → ∀ x, V (r • x) = r • V x)
    (hx : Function.Injective (![u,v,w] : Config 2 3))
    (hg : Charge.Isolates ![u,v,w] 0 g) (c d : Fin 2) (i : ι) :
    Represents ν z Δ (Y i) (Charge.charge H κ ![σ c,σ d,i] ![u,v,w] V g) := by
  have hx' : Function.Injective (Fin.cons u (![v,w] : Config 2 2)) := hx
  have ha := leg hν hS h ht hn hj hσ hθ hd hi he hV hK (k := 1)
    (fun r hr x => by rw [pow_one,hv r hr]) hx' hg c d i
  have hb := leg hν hS h ht hn hj hσ hθ hd hi he (V := fun _ => V u) contDiff_const
    (Killing.constant _) (k := 0) (fun _ _ _ => by rw [pow_zero,one_smul]) hx' hg c d i
  have hadd : V = (fun x => V (x-u)) + (fun _ => V u) := by
    funext x
    rw [Pi.add_apply,← generator hV hv x,← generator hV hv (x-u),
      ← generator hV hv u,map_sub,sub_add_cancel]
  have heq := Charge.velocity_add (τ := κ) (l := ![σ c,σ d,i]) hj hx
    (V := fun x => V (x-u)) (W' := fun _ => V u)
    (hV.comp (contDiff_id.sub contDiff_const)) contDiff_const hg.smooth hg.compact hg.flat
  rw [← hadd] at heq
  rw [heq]
  exact ha.add hb


theorem pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hσ : ∀ a, (Y (σ a)).X = (PointSource.spin z n a).X)
    (hθ : ∀ a j, (Y (θ a)).X j = Tower.flip ((Y a).X j))
    (hd : ∀ a, (Y (κ a)).Degree 3)
    (hi : ∀ a, (Y (κ a)).Invisible ν (magneticTests z)) (he : Charge.Empty H κ)
    (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ r : ℝ, 0 < r → ∀ x, V (r • x) = r • V x)
    (hx : Function.Injective (![u,v,w] : Config 2 3))
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hu : g =ᶠ[𝓝 u] fun _ => 1) (hv' : g =ᶠ[𝓝 v] fun _ => 1)
    (hw : g =ᶠ[𝓝 w] fun _ => 0) (c d : Fin 2) (i : ι) :
    Represents ν z Δ (Y i) (Charge.charge H κ ![σ c,σ d,i] ![u,v,w] V g) := by
  obtain ⟨a,ha⟩ := (Charge.isolated_small hx 0).exists
  obtain ⟨b,hb⟩ := (Charge.isolated_small hx 1).exists
  let f := Visitor.Global.scaled u a
  let k := Visitor.Global.scaled v b
  have ha' : Charge.Isolates ![u,v,w] 0 f := ha
  have hb' : Charge.Isolates ![u,v,w] 1 k := hb
  have hk : Charge.Flat ![u,v,w] g := by
    intro j
    fin_cases j
    · exact ⟨1,hu⟩
    · exact ⟨1,hv'⟩
    · exact ⟨0,hw⟩
  have heq : ∀ j : Fin 3, g =ᶠ[𝓝 (![u,v,w] j)] f+k := by
    intro j
    fin_cases j
    · filter_upwards [hu,ha'.here,hb'.there 0 (by decide)] with x h₀ h₁ h₂
      rw [Pi.add_apply,h₀,h₁,h₂,add_zero]
    · filter_upwards [hv',ha'.there 1 (by decide),hb'.here] with x h₀ h₁ h₂
      rw [Pi.add_apply,h₀,h₁,h₂,zero_add]
    · filter_upwards [hw,ha'.there 2 (by decide),hb'.there 2 (by decide)] with x h₀ h₁ h₂
      rw [Pi.add_apply,h₀,h₁,h₂,zero_add]
  rw [he.congr (g := f+k) hj _ hx hV hK hg hc hk (ha'.smooth.add hb'.smooth)
    (ha'.compact.add hb'.compact) heq,Charge.charge_add hj hx hV
      ha'.smooth ha'.compact ha'.flat hb'.smooth hb'.compact hb'.flat]
  refine (rigid_leg hν hS h ht hn hj hσ hθ hd hi he hV hK hv hx ha' c d i).add ?_
  have he' : Charge.charge H κ ![σ c,σ d,i] ![u,v,w] V k =
      Charge.charge H κ ![σ d,σ c,i] ![v,u,w] V k :=
    Charge.Repeat.charge_swap hj hn (σ c) (σ d) ![i]
      (x := u) (u := v) (y := ![w]) hx hb'.flat
  have hx' : Function.Injective (![v,u,w] : Config 2 3) := by
    have hs := hx.comp (Equiv.swap 0 1).injective
    rwa [Matrix.cons_cons_comp_swap_zero_one] at hs
  have hk' : Charge.Isolates ![v,u,w] 0 k := by
    refine ⟨hb'.smooth,hb'.compact,hb'.here,?_⟩
    intro j hj'
    fin_cases j
    · exact (hj' rfl).elim
    · exact hb'.there 0 (by decide)
    · exact hb'.there 2 (by decide)
  rw [he']
  exact rigid_leg hν hS h ht hn hj hσ hθ hd hi he hV hK hv hx' hk' d c i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive
end
