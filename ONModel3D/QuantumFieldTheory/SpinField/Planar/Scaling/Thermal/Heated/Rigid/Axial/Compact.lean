module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! A fixed separated menu of spins fits in the interior of the
radial domain. Vanishing of moving readings therefore implies
simultaneous smallness on all the separated spin tuples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}

open Stress.Fixed (Observable)
open Horizon (Scale)
open Substitute (pulse atom pegs pitch gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


open Length.Weak (level level_pos level_sq)
open Truncate.Probe (spin spin_continuous Small Spaced)
variable {v a : ℕ → ℕ} {δ ε N γ : ℝ} {d : ℕ}

def Quiet (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ) (l : ℕ → Observable → ℝ) : Prop :=
  ∀ (b : Word) (x : ℕ → Fin b.length → Site), m.Tracks b x →
    Tendsto (fun i => l i (m.sample r b x i)) atTop (𝓝 0)

private theorem fill {E : Type} (hv : StrictMono v) (x y : ℕ → E) :
    ∃ z : ℕ → E, (∀ j, z (v j) = x j) ∧ (∀ i, (¬∃ j, v j = i) → z i = y i) := by
  have h (i : ℕ) : ∃ z : E, (∀ j, v j = i → z = x j) ∧ ((¬∃ j, v j = i) → z = y i) := by
    by_cases h : ∃ j, v j = i
    · obtain ⟨j,rfl⟩ := h
      exact ⟨x j,fun k hk => congrArg x (hv.injective hk.symm),
        fun h => (h ⟨j,rfl⟩).elim⟩
    exact ⟨y i,fun j hj => (h ⟨j,hj⟩).elim,fun _ => rfl⟩
  choose z hz hz' using h
  exact ⟨z,fun j => hz _ _ rfl,hz'⟩

theorem Quiet.along (hq : Quiet m r l) (hv : StrictMono v) {X : Config 2 d} (hX : Good X)
    (c : Fin d → Fin 2) {x : ℕ → Fin d → Site}
    (hx : Tendsto (fun i => m.atSite (v i) ∘ x i) atTop (𝓝 X)) :
    Tendsto (fun i => l (v i) (Heat.Component.test (m.unit r (v i)) c (x i))) atTop (𝓝 0) := by
  classical
  let b := hX.word c
  obtain ⟨y,he,he'⟩ := fill hv x (m.round b)
  have hy : m.Tracks b y := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε hε)
    filter_upwards [Metric.tendsto_nhds.mp (m.tracks_round b) ε hε,
      eventually_ge_atTop (v n)] with i hi hi'
    by_cases h : ∃ j, v j = i
    · obtain ⟨j,rfl⟩ := h
      rw [he]
      exact hn _ (hv.le_iff_le.mp hi')
    rw [he' i h]
    exact hi
  refine ((hq b y hy).comp hv.tendsto_atTop).congr fun i => ?_
  simp only [Horizon.Scale.sample,Function.comp_apply,he]
  rfl

private theorem window {n a : ℕ} (hn : m.u n = 64*a) {δ : ℝ} {z : Site}
    (hz : δ*(12*a:ℕ) ≤ ‖z‖) : δ*(12/64) ≤ ‖m.atSite n z‖ := by
  have hp : (0:ℝ) < m.u n := Nat.cast_pos.mpr (m.pos n)
  have he : ‖m.atSite n z‖ = (m.u n:ℝ)⁻¹ * ‖z‖ :=
    norm_sample_site (reciprocal _ (m.pos n)) z
  rw [he,le_inv_mul_iff₀ hp,hn]
  exact (le_of_eq (by push_cast; ring)).trans hz

private theorem compact (hu : ∀ i, m.u i = 64*a i) (hδ : 0 < δ)
    (x : ∀ i, Fin d → Panel.Point (12*a (v i))) (hx : ∀ i, Spaced δ (x i)) :
    ∃ X : Config 2 d, Good X ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun i => m.atSite (v (k i)) ∘ (Subtype.val ∘ x (k i))) atTop (𝓝 X) := by
  let z (n : ℕ) : Config 2 d := m.atSite (v n) ∘ (Subtype.val ∘ x n)
  have hb (n) : z n ∈ Metric.closedBall 0 (1/4) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)).mpr fun j => ?_
    have hp : (0:ℝ) < m.u (v n) := Nat.cast_pos.mpr (m.pos _)
    have he : ‖z n j‖ = (m.u (v n):ℝ)⁻¹ * ‖(x n j).val‖ :=
      norm_sample_site (reciprocal _ (m.pos _)) _
    rw [he,inv_mul_le_iff₀ hp,hu]
    refine (mem_box_norm.mp (x n j).property).trans ?_
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (a (v n))]
  obtain ⟨X,hX,k,hk,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  rw [Metric.mem_closedBall,dist_zero_right] at hX
  refine ⟨X,⟨?_,?_,?_⟩,k,hk,ht⟩
  · intro i j he
    by_contra h
    have hz : δ*(12/64) ≤ ‖X i-X j‖ := ge_of_tendsto' ((tendsto_pi_nhds.mp ht i).sub (tendsto_pi_nhds.mp ht j)).norm
      fun n => by
        have hs := window (hu (v (k n))) ((hx (k n)).2 i j h)
        have hf (a b : Site) : m.atSite (v (k n)) (a-b) =
            m.atSite (v (k n)) a - m.atSite (v (k n)) b := by
          funext l
          simp only [Horizon.Scale.atSite,position,Pi.sub_apply,Int.cast_sub,mul_sub]
        rw [hf] at hs
        exact hs
    rw [he,sub_self,norm_zero] at hz
    exact (not_lt_of_ge hz) (by positivity)
  · intro i he
    have hz := ge_of_tendsto' (tendsto_pi_nhds.mp ht i).norm
      (fun n => window (hu (v (k n))) ((hx (k n)).1 i))
    rw [he,norm_zero] at hz
    exact (not_lt_of_ge hz) (by positivity)
  intro i
  rw [← interaction_radius]
  exact (Collision.Ring.radius_le_two_norm _).trans_lt (by
    linarith only [hX,norm_le_pi_norm X i])

theorem Quiet.label (hq : Quiet m r l) (hu : ∀ i, m.u i = 64*a i)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i))
    (hN : 0 < N) (hδ : 0 < δ) (c : Fin d → Fin 2) :
    ∀ᶠ i in atTop, ∀ x : Fin d → Panel.Point (12*a i), Spaced δ x →
      |l i (spin c x)| ≤ δ * N * level (m.β i) (12*a i)^d := by
  obtain ⟨B,hB,h⟩ := level_lower m r
  have hf : Tendsto (fun i => ((12*a i:ℕ):ℝ)/m.u i) atTop (𝓝 (12/64:ℝ)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [eq_div_iff (Nat.cast_pos.mpr (m.pos _)).ne',hu]
    push_cast
    ring
  have h₀ := h (by norm_num) hf
  by_contra hb
  obtain ⟨v,hv,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hb)
  push Not at hbad
  choose x hx hh using hbad
  obtain ⟨j,_,hj⟩ := strictMono_subseq_of_tendsto_atTop hv
  obtain ⟨X,hX,k,hk,hz⟩ := compact (v := v ∘ j) hu hδ (fun i => x (j i)) (fun i => hx _)
  let w := (v ∘ j) ∘ k
  have hw := hj.comp hk
  have ht := hq.along hw hX c hz
  have hc : 0 < δ * N * (B/((12/64:ℝ)^Δ))^d := by positivity
  have ht' := ht.abs
  rw [abs_zero] at ht'
  obtain ⟨i,hi,h₁,h₂⟩ := ((ht'.eventually_lt_const hc).and
    (hw.tendsto_atTop.eventually (h₀.and hr))).exists
  let n := w i
  have hy := unit_pos m r n
  have h₃ : B/((12/64:ℝ)^Δ) ≤ m.unit r n * level (m.β n) (12*a n) :=
    (div_le_iff₀' (by positivity)).mpr (by rw [← mul_assoc]; exact h₁)
  have he : Heat.Component.test (m.unit r n) c (Subtype.val ∘ x (j (k i))) =
      (m.unit r n)^d • spin c (x (j (k i))) := by
    funext σ
    simp only [Heat.Component.test,Truncate.Probe.spin,Function.comp_apply,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Pi.smul_apply,smul_eq_mul]
  change |l n (Heat.Component.test (m.unit r n) c (Subtype.val ∘ x (j (k i))))| < _ at hi
  rw [he,h₂.smul _ _ (spin_continuous c _),abs_mul,abs_of_pos (pow_pos hy _)] at hi
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ d)
    (mul_pos hδ hN).le
  rw [mul_pow,mul_left_comm] at h₄
  exact (not_lt_of_ge (hi.le.trans h₄)) (mul_lt_mul_of_pos_left (hh _) (pow_pos hy d))

theorem Quiet.small (hq : Quiet m r l) (hu : ∀ i, m.u i = 64*a i)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i))
    (hN : 0 < N) (hδ : 0 < δ) (n : ℕ) :
    ∀ᶠ i in atTop, Small (m.β i) (l i) (12*a i) n N δ := by
  have h := eventually_all.mpr fun d : Fin (n+1) =>
    eventually_all.mpr fun c : Fin d.val → Fin 2 => hq.label hu hr hN hδ c
  exact h.mono fun _ hi d hd c => hi ⟨d,Nat.lt_succ_of_le hd⟩ c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
