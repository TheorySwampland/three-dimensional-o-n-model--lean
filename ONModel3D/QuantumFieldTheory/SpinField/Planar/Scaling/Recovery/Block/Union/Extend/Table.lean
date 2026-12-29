module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate

/-! Split each finite table into a sum over the interior bit string.
Each summand has one interior indicator and one exterior reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend

open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)
open Cell (read Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
variable {s : Setting ρ} {X Y : Field 2 → ℝ} {b c : ℕ → Cut} {j : ℕ}

theorem Remote.table (h : Remote s) (hb : Block.Generates s.U s.μ b)
    (hc : Block.Generates (closure s.U)ᶜ s.μ c) (j : ℕ)
    (u : Row j × Row j → ℝ) : Known s (fun ω => u (pair b c j ω)) := by
  classical
  let keep (r t : Row j) : ℝ := if t = r then 1 else 0
  let piece (r : Row j) (ω : Field 2) := keep r (read b j ω) * u (r, read c j ω)
  have he : (fun ω => u (pair b c j ω)) = fun ω => ∑ r, piece r ω := by
    funext ω
    simp [piece, keep, pair, ite_mul]
  rw [he]
  refine known_sum (Y := piece) fun r => ?_
  have hr := h.row hc j (fun v => u (r,v))
  have hu (ω : Field 2) :
      |u (r,read c j ω)| ≤ ∑ v, ‖u (r,v)‖ :=
    (Real.norm_eq_abs _).symm.trans_le (Strong.Coupling.row_bound (fun v => u (r,v)) _)
  refine hr.product hu ((measurable_of_finite (keep r)).comp (local_read hb j)) ?_ ?_
    (record_limit s hb j (keep r))
  · intro ω
    unfold keep
    split <;> simp
  filter_upwards [s.available b hb j] with n hn
  exact (measurable_of_finite (keep r)).comp hn

theorem Remote.project (h : Remote s)
    (hm : ∃ Y : Field 2 → ℝ, Measurable[info s.U ⊔ info (closure s.U)ᶜ] Y ∧
      X =ᵐ[s.μ.toMeasure] Y)
    (hX : MemLp X 2 s.μ.toMeasure) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 s.ν.toMeasure)
    (hx : Match ρ (fun n ξ => Z n (s.π n ξ)) (fun ξ => X (s.G ξ))) :
    Project s Z X := by
  obtain ⟨b,hb⟩ := Block.generates s.U s.μ
  obtain ⟨c,hc⟩ := Block.generates (closure s.U)ᶜ s.μ
  refine extend hX hZ hx fun ε hε => ?_
  obtain ⟨j,u,he⟩ := approximate hb hc hm hX hε
  exact ⟨_,h.table hb hc j u,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend
end
