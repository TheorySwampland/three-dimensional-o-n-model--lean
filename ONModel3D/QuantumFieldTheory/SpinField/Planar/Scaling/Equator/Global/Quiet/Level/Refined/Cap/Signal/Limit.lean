module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Sample

/-! The edge in the definition of the belt mass is the only possible limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores joined combined joined_fine)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open scoped Topology InnerProductSpace

variable {β ι κ : Type} [Fintype β] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {E T V : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x z : β → H} {c : β → ℝ}
    {y Ω : H} {s a b r u C : ℝ} {B : VonNeumannAlgebra H} {U : Motion H}

open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
variable {K : Submodule ℂ H} {q l A R t : ℝ} {N S : Set ℂ} {p : ℂ} {n : ℕ}
    {w : H}

open Cap.Window (Series)
variable {N₀ : ℕ} {d : ℕ → ℝ} {v₀ : ℕ → β → ℝ}

local notation "P" => placed (planeNet G.net) s

variable [TopologicalSpace.SeparableSpace H]
    {i : Cyclic B G.vacuum} {j : Cyclic B.commutant G.vacuum}

theorem Forecast.summable (h : Forecast P G.vacuum U K i j u t E T N₀ d)
    (m : State G y s) (hl : Refinement.Length E C)
    (g : Read.Dyadic.Detects P G.vacuum) (hi : P T ≤ B)
    (hd : Summable (fun n => d n / min (step t n) (step t (n+1))))
    {a b : H} (hp : Quarter.Pairs i j a b 1)
    (hx : ‖a‖ = 1) (hz : b ∈ K) {v w : ℕ → ℝ}
    (hv : Series P a G.vacuum u (step t) E T v)
    (hw : Series P a G.vacuum u (step t) E T w) :
    Summable (fun n => |v n - w (n+1)|) := by
  refine Summable.of_norm_bounded_eventually_nat
    ((hd.mul_left (C * Boundary.multiplier 40 40)).mul_left
      ‖Scalar.center G.vacuum U (total (fun _ : Unit => 1) (fun _ => b))‖) ?_
  filter_upwards [hv,(tendsto_add_atTop_nat 1).eventually hw,eventually_ge_atTop N₀] with n hn hk hs
  obtain ⟨ι,h₁,h₂,D,f,l,hf⟩ := hn
  obtain ⟨γ,h₃,h₄,L,r,k,hr⟩ := hk
  have he := h.diff m hl g hi (fun _ : Unit => 1) (x := fun _ => a) (z := fun _ => b)
    (fun _ => hp) (fun _ => hx) (fun _ => hz) hs
    (a := fun _ => v n) (b := fun _ => w (n+1))
    ⟨ι,h₁,h₂,D,fun _ => f,fun _ => l,fun _ => hf⟩
    ⟨γ,h₃,h₄,L,fun _ => r,fun _ => k,fun _ => hr⟩
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  simpa only [Fintype.sum_unique,one_mul,Real.dist_eq] using he

theorem Forecast.limit (h : Forecast P G.vacuum U K i j u t E T N₀ d)
    (m : State G y s) (hl : Refinement.Length E C)
    (g : Read.Dyadic.Detects P G.vacuum) (hi : P T ≤ B)
    (hd : Summable (fun n => d n / min (step t n) (step t (n+1))))
    {a b : H} (hp : Quarter.Pairs i j a b 1)
    (hx : ‖a‖ = 1) (hz : b ∈ K) {v : ℕ → ℝ}
    (hv : Series P a G.vacuum u (step t) E T v) :
    Tendsto v atTop (𝓝 (Window.edge P a G.vacuum u (step t) E T)) := by
  have hc : CauchySeq v := cauchySeq_of_summable_dist
    (by simpa only [Real.dist_eq] using h.summable m hl g hi hd hp hx hz hv hv)
  obtain ⟨l,hl'⟩ := cauchySeq_tendsto_of_complete hc
  have hm : ∃ r, ∃ w, Series P a G.vacuum u (step t) E T w ∧ Tendsto w atTop (𝓝 r) :=
    ⟨l,v,hv,hl'⟩
  rw [Window.edge,dite_eq_left hm]
  obtain ⟨w,hw,ht⟩ := hm.choose_spec
  have h₁ := (hl'.sub (ht.comp (tendsto_add_atTop_nat 1))).abs
  have h₂ := (h.summable m hl g hi hd hp hx hz hv hw).tendsto_atTop_zero
  exact (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique h₁ h₂))) ▸ hl'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
