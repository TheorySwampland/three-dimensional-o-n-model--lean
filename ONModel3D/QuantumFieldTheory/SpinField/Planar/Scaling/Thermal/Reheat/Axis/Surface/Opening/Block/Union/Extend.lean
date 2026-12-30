module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Prediction

/-! Extend remote prediction to all square-integrable tests of the
interior and exterior records, including their joint observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend

open Planar.Recovery
open Recovery.Block.Union.Extend (Match pair approximate local_read)
open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)
open Cell (read Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
variable {s : Setting ρ} {X Y : Field 2 → ℝ} {b c : ℕ → Cut} {j : ℕ}

theorem Remote.table (h : Remote s) (hb : Recovery.Block.Generates s.U s.μ b)
    (hc : Recovery.Block.Generates (closure s.U)ᶜ s.μ c) (j : ℕ)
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
    (hZ : ∀ n, MemLp (Z n) 2 (s.ν n).toMeasure)
    (hx : Match ρ (fun n ξ => Z n (s.π n ξ)) (fun ξ => X (s.G ξ))) :
    Project s Z X := by
  obtain ⟨b,hb⟩ := Recovery.Block.generates s.U s.μ
  obtain ⟨c,hc⟩ := Recovery.Block.generates (closure s.U)ᶜ s.μ
  refine extend hX hZ hx fun ε hε => ?_
  obtain ⟨j,u,he⟩ := approximate hb hc hm hX hε
  exact ⟨_,h.table hb hc j u,he⟩

variable {I : Type} {A : ℕ → I → Set Site}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ℕ → ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {U V : Set (Point 2)}

/-- Extend the remote cylinder estimate through the interior and exterior
records, allowing an arbitrary mean-square approximation on the coupling. -/
theorem strong (hS : IsRawField S) (hp : ∀ n, Measurable (π n))
    (hl : ∀ n, ρ.map (π n) = (ν n).toMeasure) (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => Strong.Mesh.field S (fun _ => z n) (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hc : Recovery.Block.Contains U a (fun n => ⋃ i, A n i))
    (hu : ∀ Y : Field 2 → ℝ, Cylinder (closure U)ᶜ Y → (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun n => ∫ ξ, (((ν n).toMeasure[Y ∘ Strong.Mesh.field S (fun _ => z n) (a n) |
        ⨆ i, Cell.information (A n i)]) (π n ξ) -
        (μ.toMeasure[Y | info U]) (G ξ))^2 ∂ρ) atTop (𝓝 0))
    {X : Field 2 → ℝ}
    (hm : ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧ X =ᵐ[μ.toMeasure] Y)
    (hX : MemLp X 2 μ.toMeasure) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 (ν n).toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, (((ν n).toMeasure[Z n | ⨆ i, Cell.information (A n i)]) (π n ξ) -
      (μ.toMeasure[X | info U]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  have hf (n : ℕ) : Measurable (Strong.Mesh.field S (fun _ => z n) (a n)) := (lattice_scaled hS (fun _ => z n) (a n)).1
  have he (b : ℕ → Cut) (hb : Recovery.Block.Generates U μ b) (j : ℕ) :
      ∀ᶠ n in atTop, Measurable[⨆ i, Cell.information (A n i)]
        (fun σ => read b j (Strong.Mesh.field S (fun _ => z n) (a n) σ)) := by
    filter_upwards [Opening.Block.Prediction.available hS z hb hc j] with n hn
    rw [Recovery.Block.Union.information]
    exact Cell.measurable_local ((Cell.measurable_read b j).comp (hf n))
      (Cell.depends_read b j hn)
  let s : Setting ρ :=
    ⟨ν,μ,U,fun n => Strong.Mesh.field S (fun _ => z n) (a n),π,G,fun n => ⨆ i, Cell.information (A n i),
      fun n => ⟨hp n,hl n⟩,⟨hG,hg⟩,fun n => Recovery.Block.Union.information_le (A n),hf,ht,he⟩
  exact Remote.project (s := s) (X := X) hu hm hX hZ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend
