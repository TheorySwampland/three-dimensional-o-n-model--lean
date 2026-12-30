module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Observer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The central input paired with a backward heat trajectory
defines a linear observer. The price bound is uniform for all
positions inside a prescribed bounded region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap.Traction
open Thermal.Exclusion.Delete.Exterior hiding position
open Thermal.Exclusion.Detection.Mixing.Purify (constant bounded_constant constant_price)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Planar.Stress.Fixed.Construction.WallGate (cost_inner)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {φ : RealTest}
    {Q : FieldLaw 2} {R B D A : ℝ} {m : Mesh ν F φ Q R} {X : ℕ → Observable}
    {u : Ultrafilter ℕ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}
    {r q : ℕ → ℕ}

variable {N : ℕ → ℕ} {P : Fiber} [CompleteSpace P.E] {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {J : Conjugation H}
    {l : Flow (UniqueCFT.Geometry.Wedge.Motion H)} {v : ℝ → H}


structure Setup (m : Mesh ν F φ Q R) (u : Ultrafilter ℕ) (N r : ℕ → ℕ)
    (X : ℕ → Observable) (A : ℝ) : Prop where
  large : (u : Filter ℕ) ≤ atTop
  size : 0 < R
  scale : Tendsto (fun i => (m.spacing i).val * N i) u (𝓝 1)
  radius : ∀ᶠ i in u, 2 ≤ r i ∧ r i ≤ m.radius i
  positive : 0 < A
  priced : Thermal.Exclusion.Detection.Mixing.Priced ↑u r X A

theorem Setup.ratio (h : Setup m u N r X A)
    (hq : Tendsto (fun i => (m.spacing i).val * q i) atTop (𝓝 B)) :
    Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 B) := by
  have h₁ := (hq.mono_left h.large).div h.scale one_ne_zero
  rw [div_one] at h₁
  exact h₁.congr fun i => mul_div_mul_left _ _ (m.spacing i).property.ne'

def join (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F φ Q R) (X : ℕ → Observable) :
    Table →ₗ[ℝ] (ℕ → Observable) where
  toFun Z i := X i * m.read hν Z i
  map_add' Y Z := by
    funext i
    rw [Pi.add_apply,Mesh.read,sample_add,mul_add]
    rfl
  map_smul' c Y := by
    funext i
    rw [RingHom.id_apply,Pi.smul_apply,Mesh.read,sample_smul,mul_smul_comm]
    rfl

theorem join_apply (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F φ Q R)
    (X : ℕ → Observable) (Z : Table) (i : ℕ) :
    join hν m X Z i = X i * m.read hν Z i := rfl

variable {L : (ℕ → Observable) →ₗ[ℝ] ℝ}

theorem observer (hν : IsFreeBoundaryState betaChi ν)
    (h : Setup m u N r X A) (g : Planes C N j p) (hh : Heats J l p) (hv : Backward p v)
    (hL : ∀ Y a, Against C N j v Y a → L Y = a) :
    Observer hν F φ Q R (L.comp (join hν m X)) := by
  obtain ⟨c,hc,hcost⟩ := cost_inner Current.bounded_twist
  have hR := h.size
  have hA := h.positive
  have hQ : Q ∈ clusterLaws ν F φ := ⟨m.spacing,m.vanishing,m.law⟩
  constructor
  intro B hB
  let S := 4*R + 4*B
  have hS : 0 < S := by unfold S; positivity
  have h₄ : 4*R < S := lt_add_of_pos_right _ (by positivity)
  let m' := m.shift 0 S hS.le
  have hr' := h.ratio (q := m'.radius) m'.scale
  have hp' := (m'.positive hS).filter_mono h.large
  let K := max 1 (max c (c^2 * A * ‖v (32*S)‖))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,hK,?_⟩
  intro n z ρ M Z ha hb hm
  let Y := join hν m X (∏ i, place (z i) (Z i))
  have hi (i) : ‖z i‖ + 4*ρ i < S := by
    unfold S
    linarith only [hb i,hR,norm_nonneg (z i)]
  have hM (i) := (hm i).nonneg hQ (ha.size i).le
  have h₁ (e : ℝ) (he : 0 < e) :
      |L Y| ≤ K^(n+1) * ∏ i, (M i + e) := by
    let T := fun i => M i + e
    have hp (i) : M i < T i := lt_add_of_pos_right _ he
    have ht : 0 < ∏ i, T i :=
      Finset.prod_pos fun i _ => (hM i).trans_lt (hp i)
    have hy : Thermal.Exclusion.Detection.Mixing.Priced ↑u m'.radius Y
        (c^(n+1)*(A * ∏ i, T i)) :=
      group_price hc hcost hp' hA.le h.priced
        (load hν h.large hR h.radius h.priced m'.radius m'.scale h₄ ha hi hm hp)
    obtain ⟨x,hx,hbound⟩ := against_bound hh hv g hc hcost hS hr' (by positivity) hy le_rfl
    rw [hL Y x hx]
    refine hbound.trans ?_
    have heq : c * (c^(n+1)*(A * ∏ i, T i)) * ‖v (32*S)‖ =
        (c^2*A*‖v (32*S)‖) * c^n * ∏ i, T i := by ring
    rw [heq,pow_succ' K]
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    have hck : c ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      (pow_le_pow_left₀ hc.le hck n) (by positivity) (zero_le_one.trans hK)
  have hc' : Continuous (fun e : ℝ => K^(n+1) * ∏ i, (M i + e)) := by fun_prop
  have ht := ge_of_tendsto ((hc'.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))) (show ∀ᶠ e : ℝ in 𝓝[>] 0, |L Y| ≤ K^(n+1) * ∏ i, (M i + e) by
      filter_upwards [self_mem_nhdsWithin] with e he using h₁ e he)
  simp only [add_zero] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
