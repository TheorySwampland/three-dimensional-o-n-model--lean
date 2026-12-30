module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Kinship
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Approach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The explicit potentials of the subtracted spin function. The one of a
coarse cell and the sum of those of its children differ by a constant
and unit shift differences of slim vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Layer.Band
open Recovery.Letter (Sensor)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Spin (joint)
open Stress.Fixed.Construction.Mesh.Root (Block.center Block.width)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem turn_supported (L : ℕ) (e : Fin 3 → Bool) (j : Fin 3) : Supported (6*(2*L+1)) (turnGen L e j) := by
  unfold turnGen
  split_ifs
  · exact Supported.zero _
  · have hr := rim_abs (ori e j.val) (Q := 6*(2*L+1)) (by positivity)
    have hf (k : Fin 3) := near_first L k
    push_cast at hf
    refine supported_plate (fun k => ?_) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · have := abs_le.mp (hr k).le
      push_cast
      exact this
    · have := hf k
      push_cast
      constructor <;> linarith only [this.1,this.2,(Int.natCast_nonneg L)]
    · have := hf k
      push_cast
      constructor <;> linarith only [this.1,this.2,(Int.natCast_nonneg L)]
    · push_cast
      constructor <;> linarith only [(Int.natCast_nonneg L)]
    · push_cast
      constructor <;> linarith only [(Int.natCast_nonneg L)]
    · have := hf j
      push_cast
      constructor <;> linarith only [this.1,this.2,(Int.natCast_nonneg L)]

theorem leg_supported (m : ℕ) (i : Choice m) (j : Fin 3) : Supported (6*(2*m+1)) (legGen m i j) := by
  let s := 2*m+1
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hsz : 2*(m:ℤ)+1 = (s:ℤ) := by simp only [s]; push_cast; ring
  have hnear (j k : Fin 3) : |stage (first m) (bias i) j.val k| ≤ 2*(s:ℤ) := abs_le.mpr (near_stage i j.val k)
  have hend (j : Fin 3) : stage (first m) (bias i) j.val j + bias i j = base i j := by
    simp only [stage_self,bias]
    ring
  refine supported_lane (fun k => ?_) (fun k => ?_) (fun k => ?_) ?_
  · rw [rim_abs _ (by positivity)]
    push_cast
    exact le_rfl
  · have := hnear j k
    push_cast at this ⊢
    linarith only [this,hs₀,hsz]
  · have := abs_le.mp (hnear j k)
    rw [abs_le]
    push_cast at this ⊢
    constructor <;> linarith only [this.1,this.2,hs₀,hsz]
  · rw [hend,abs_le]
    have := near_base i j
    push_cast at this ⊢
    constructor <;> linarith only [this.1,this.2,hs₀,hsz]

theorem gen_supported (L : ℕ) (j : Fin 3) : Supported (6*(2*L+1)) (gen L j) :=
  Supported.sum _ fun i _ => ((turn_supported L i.1 j).sub (leg_supported L i j)).mul _

theorem level_measurable {R : ℕ} {G : Fin 3 → Ω → ℝ} (ν : ProbabilityMeasure Ω) (L : ℕ)
    (hG : ∀ j, Supported R (G j)) : Measurable (level ν L G) ∧ ∃ B, ∀ σ, |level ν L G σ| ≤ B := by
  choose B hB using fun j => (hG j).bounded
  refine ⟨(Finset.measurable_sum _ fun j _ => ((hG j).measurable.comp (continuous_shift _).measurable).sub
    (hG j).measurable).add_const _,∑ j, (B j+B j) + |∫ τ, reading L τ ∂ν.toMeasure|,fun σ => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) le_rfl)
  exact (abs_sub _ _).trans (add_le_add (hB j _) (hB j _))

namespace Tier

/-- The subtracted function of the coarse cell against its children. -/
theorem spin_glide {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ (m : ℕ) (B : ℕ → ℝ), (∀ k, 0 ≤ B k) → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {L : ℕ}
        {p : Letters A} {O : Sensor A 0 (Tree.combine m L)} {κ δ : ℝ} (h : Reported ν p O κ δ) (hh : Homogeneous p),
        δ ≤ δ₀ → 1 ≤ L → Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
        Glides hh h.entries_pos (2*k) d D (h.vector fun _ σ => level ν (Tree.combine m L) (gen (Tree.combine m L)) σ -
          ∑ u ∈ box m, level ν L (gen L) (StatisticalMechanics.shift (Block.center 0 L u) σ)) := by
  obtain ⟨δ₀,hδ₀,happ⟩ := approach hν
  refine ⟨δ₀,hδ₀,fun k hk m B hB => ?_⟩
  obtain ⟨C,hC,hsoft⟩ := soft_family hν m B hB
  obtain ⟨d,hd,C₂,hC₂,happ⟩ := happ k hk 1 one_pos 60
  let M := max 1 (C (4*k)^(4*k))
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨d,hd,C₂*(0+M),by positivity,?_⟩
  intro A _ _ _ _ L p O κ δ h hh hδ hL ht
  obtain ⟨X,hX,he⟩ := hsoft L _ hL ht
  have hS : (2*m+1)*(2*L+1) = 2*Tree.combine m L+1 := by
    unfold Tree.combine Block.width
    ring
  have hsup (j : Fin 3) : Supported (60*(2*Tree.combine m L+1)) (X j) := hS ▸ (hX j).1
  let c := (∫ τ, reading (Tree.combine m L) τ ∂ν.toMeasure) - ∑ u ∈ box m, ∫ τ, reading L τ ∂ν.toMeasure
  have hf : (fun (_ : Site → A) (σ : Ω) => level ν (Tree.combine m L) (gen (Tree.combine m L)) σ -
      ∑ u ∈ box m, level ν L (gen L) (StatisticalMechanics.shift (Block.center 0 L u) σ)) =
        fun _ σ => ∑ j, nabla (2*Tree.combine m L+1) j (X j) σ + c := by
    funext _ σ
    have h₁ := he σ
    have hn (u : Site) : node (2*L+1) 0 u = Block.center 0 L u := by
      funext j
      simp [node,Block.center,Block.width]
    simp only [hn,hS] at h₁
    simp only [level,sum_add_distrib]
    rw [← h₁]
    ring
  have hl (j : Fin 3) : Local 0 fun (_ : Site → A) σ => nabla (2*Tree.combine m L+1) j (X j) σ := by
    obtain ⟨B',hB'⟩ := (hsup j).bounded
    exact local_spins (((hsup j).measurable.comp (continuous_shift _).measurable).sub (hsup j).measurable)
      (B := B'+B') fun σ => (abs_sub _ _).trans (add_le_add (hB' _) (hB' _))
  refine ⟨c,fun j => h.vector fun _ => X j,fun j => ?_,?_⟩
  · have hc := supported_centered (A := A) (hsup j)
    refine happ (H := fun _ _ => X j) h hδ le_rfl hM (fun R _ => hc.mono (Nat.le_add_left _ _)) (fun R _ => ?_)
      fun R _ => ?_
    · have h₁ := extent_power (P := O) (ν := ν) hc.toLocal (show 0 < 4*k by omega)
      rw [← h₁,extent_spins (hsup j).measurable]
      exact (pow_le_pow_left₀ lpNorm_nonneg ((hX j).2.size (4*k) (by omega)) _).trans (le_max_right _ _)
    · rw [sub_self,zero_mul]
      exact (Slim.zero (hp := h.entries_pos) (d := d)).whole
  · rw [hf,h.vector_add (Local.sum univ fun j _ => hl j) (flat_local c),h.vector_sum univ fun j _ => hl j,
      vector_const,add_comm]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => vector_jump hν h hh (hsup j) j)

end Tier
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
