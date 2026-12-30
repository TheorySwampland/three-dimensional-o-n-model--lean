module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Group

/-! Recover the two spin offsets after grouping uncentered corners.
This keeps the limiting correction of the prescribed chain. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Tier (drop rule)
open Real (exp)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype X] {L m : ℕ} {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)}
    {K : Channel (width m) A} {p q : Letters A} {κ δ : ℝ}

theorem uncenter (h : Reported ν q P κ δ) {J : Ω → ℝ} {U : Hilbert q}
    (hJ : Local 0 fun _ : Site → A => J)
    (ht : Tendsto (fun R => h.vector (rung P J R)) atTop (𝓝 U)) :
    Tendsto (fun R => h.vector (Tier.corner P R)) atTop (𝓝 (U + h.vector fun _ => J)) := by
  refine (ht.add_const _).congr fun R => ?_
  have he : h.vector (rung P J R) = h.vector (Tier.corner P R) - h.vector fun _ => J :=
    h.vector_sub (Tier.corner_local h.positive h.one h.floor _).toLocal (hJ.mono (Nat.zero_le _))
  exact (congrArg (· + h.vector fun _ => J) he).trans (sub_add_cancel _ _)

theorem advance_spins (hν : IsFreeBoundaryState betaChi ν)
    (h : Reported ν p O κ δ) (h' : Reported ν q P κ δ) (hh' : Homogeneous q)
    (hc : Meet.Mixing.Interior K) (hk : K.push q = p)
    (hu : Tier.Under (grouped P m) O (rule hc)) {J : Ω → ℝ}
    (hJ : Local 0 fun _ : Site → A => J) :
    advance hh' h'.entries_pos hk (h'.vector fun _ => J) =
      h.vector fun _ σ => ∑ u ∈ box m, J (StatisticalMechanics.shift (Block.center 0 L u) σ) := by
  have hl (u : Site) : Local 0 fun (_ : Site → A) σ => J (StatisticalMechanics.shift (Block.center 0 L u) σ) := by
    obtain ⟨B,hB⟩ := hJ.bounded
    let w : Site → A := Classical.arbitrary _
    exact local_spins ((hJ.measurable w).comp (continuous_shift _).measurable) fun _ => hB w _
  have he : blockSum hh' m (h'.vector fun _ => J) =
      h'.vector fun _ σ => ∑ u ∈ box m, J (StatisticalMechanics.shift (Block.center 0 L u) σ) := by
    rw [block_sum,h'.vector_sum (box m) fun u _ => hl u]
    exact sum_congr rfl fun u _ => (h'.vector_carry hν hh' hJ u).symm
  rw [advance_apply,he]
  have ht := Tier.transfer h h' hc hk hu (N := 0)
    ((Local.sum (box m) fun u _ => hl u).mono (Nat.zero_le (combine 0 m)))
  rw [← ht]
  exact congrArg h.vector (Tier.drop_spins hu 0 _)

theorem offset (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ {A X : Type} [Fintype A] [Fintype X] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Nonempty A] {L m : ℕ} {K : Channel (width m) A}
      {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)} {p q : Letters A} {κ δ : ℝ}
      (h : Reported ν p O κ δ) (h' : Reported ν q P κ δ) (hh : Homogeneous p) (hh' : Homogeneous q)
      (hc : Meet.Mixing.Interior K) (hk : K.push q = p),
      Tier.Under (grouped P m) O (rule hc) → δ ≤ δ₀ →
      ∀ {D : Sensor X 0 (combine m L)} {a : X → Word A m} {b : X → A}
        {k : ℕ} {d M : ℝ} {f : Payment X} {U : Hilbert p} {V : Hilbert q} {J H : Ω → ℝ},
      Journey h hh D b k d M f (grouped P m) O a b (rule hc) direct →
      Local 0 (fun _ : Site → A => J) → Local 0 (fun _ : Site → A => H) →
      Tendsto (fun R => h.vector (rung O J R)) atTop (𝓝 U) →
      Tendsto (fun R => h'.vector (rung P H R)) atTop (𝓝 V) →
      Priced h hh D b k d M f (U - advance hh' h'.entries_pos hk V +
        h.vector fun _ σ => J σ - ∑ u ∈ box m, H (StatisticalMechanics.shift (Block.center 0 L u) σ)) := by
  obtain ⟨δ₀,hδ₀,hgroup⟩ := grouped_limit hν
  refine ⟨δ₀,hδ₀,?_⟩
  intro A X _ _ _ _ _ L m K P O p q κ δ h h' hh hh' hc hk hu hδ D a b k d M f U V J H
    hj hJ hH hU hV
  obtain ⟨_,Z,hZ,ht⟩ := hj
  have h₁ := uncenter h hJ hU
  have h₂ := hgroup h h' hh' hc hk hu hδ (uncenter h' hH hV)
  have he := tendsto_nhds_unique (h₁.sub h₂) (ht.congr fun R =>
    congrArg (· - observed h (grouped P m) (rule hc) R) (observed_self h R))
  have hl (u : Site) : Local 0 fun (_ : Site → A) σ => H (StatisticalMechanics.shift (Block.center 0 L u) σ) := by
    obtain ⟨N,hN⟩ := hH.bounded
    let w : Site → A := Classical.arbitrary _
    exact local_spins ((hH.measurable w).comp (continuous_shift _).measurable) fun _ => hN w _
  rw [map_add,advance_spins hν h h' hh' hc hk hu hH,add_sub_add_comm,
    ← h.vector_sub hJ (Local.sum (box m) fun u _ => hl u)] at he
  exact he.symm ▸ hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
