module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Physical.Table
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose uniform local constants and the two outer price schedules before fixing the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Set Metric Real Biarc
open Latitude (belt widths)
open Refined.Cell (envelope Seam)
open Loop (patch)
open Loop.Ratio (radius)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Ledger (Bank balance amount)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {ξ : ℝ → H}
    {n : ℕ} {A h L l a b s C R θ κ u v t T D B γ q q' : ℝ} {p z y : ℂ} {f k : Frame}
    {F E U V W : Set ℂ} {e : Bool} {j : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

open Filter MeasureTheory
open scoped Topology
variable {D₁ D₂ t₁ t₂ K₁ K₂ r : ℝ}

structure Rates (G : Ground H) (ξ : ℝ → H) (T D K L t : ℝ) : Prop where
  source : Wing.Setting G ξ T D
  arm : t ∈ Icc (10^16*L) Pivot.Tent.arm
  total : ∀ u v : ℝ, |u| ≤ 1/100 → |v| ≤ 1/100 → ∀ e : Bool,
    Integral.Receipt (fun r c => Toll (ξ T) (planeNet G.net) (sign e (Tip.bend (r+u)))
      (sign e (Tip.bend (r+v))) L t c c) (K*Integral.weight L)

theorem rates (hs : Wing.Setting G ξ T D) (h : Strong.Hinge.Priced (ξ T) 𝓜 l a D)
    (hl : 0 < l) (ha : 0 < a) : ∃ t K : ℝ, 0 < K ∧
      ∀ᶠ L in 𝓝[>] (0:ℝ), Rates G ξ T D K L t := by
  obtain ⟨t,K,hK,hg⟩ := Integral.receipts h hs.pos hl ha
  exact ⟨t,K,hK,hg.mono fun _ hh => ⟨hs,hh.1,hh.2⟩⟩

structure Terms (G : Ground H) (x : H) (n : ℕ) (C B γ L : ℝ) : Prop where
  bank : Bank G x
  ready : ∀ j ∈ patch, Tail.Ready G x (orbit j) (radius j)
  const : 0 < B
  power : 0 < γ
  rate : ∀ R ∈ Ioc (0:ℝ) (2000*L), Tail.Local G x n C B γ R

theorem terms [TopologicalSpace.SeparableSpace H] (b₀ : Bank G x)
    (hx : Witness.TableReady G x) (n : ℕ) (hC : 1 ≤ C) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ L in 𝓝[>] (0:ℝ), Terms G x n C B γ L := by
  obtain ⟨B,γ,hB,hg,hy⟩ := Tail.local_bound hx.1 n hC
  obtain ⟨R,hR,hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hy
  refine ⟨B,γ,hB,hg,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (show 0 < R/2000 from div_pos hR (by norm_num)))] with L hL
  exact ⟨b₀,hx.2,hB,hg,fun a ha => hw ⟨ha.1,by
    change L < R/2000 at hL
    linarith only [hL,ha.2]⟩⟩

def error (B γ A L D : ℝ) :=
  B*(2000*L)^γ*(2000*L) + 3 * price A L D 0 0

def multiplier : ℝ := 6*10^100

theorem split (B γ A L D₁ D₂ u v : ℝ) :
    B*(2000*L)^γ*(2000*L) + 3*(price A L D₁ u u + price A L D₂ v v) =
      error B γ A L (D₁+D₂) + multiplier*(u+v) := by
  unfold error multiplier price
  ring

theorem error_nonneg (d : Size C h L A) (hB : 0 < B) (hD : 0 ≤ D) :
    0 ≤ error B γ A L D := by
  have hL := d.small.1
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (price_nonneg d hD le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
