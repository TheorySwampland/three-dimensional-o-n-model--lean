module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Fit.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The vacuum and the prepared vector have the same polynomial bound on every admissible cut. This avoids a separate mesh-dependent vacuum constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

variable {κ : Type} [DecidableEq κ] [Fintype κ] {J : Finset κ → VonNeumannAlgebra H}
    {S N A L : Finset κ} {test : κ → κ → Prop} {l : Finset κ → ℝ}
    {r : ℝ} {Y : H →L[ℂ] H}

theorem pair (m : Parity.Bounded J Ω) (hS : J S ≤ B)
    (h : Cut test (· ⊆ S) N A L)
    (hg : Growth B Ω (J N) (J L) (J A) C 30) (hc : 0 ≤ C)
    (hr : 1 ≤ r) (hy : Y ∈ B.commutant) (hn : ‖Y‖ ≤ Real.exp r)
    (hx : ‖Y Ω‖ = 1) (w : Restricted J (Y Ω) Ω test S l) :
    |four l N A L| ≤ 2*(C+8)*r^31 := by
  have hΩ := m.vacuum.unit
  have hi : join (join (J N) (J L)) (J A) ≤ B := by
    rw [← m.union,← m.union,Finset.union_assoc,Finset.union_comm L A,← Finset.union_assoc]
    exact (m.mono h.valid).trans hS
  have hb := hg.polynomial hΩ hc hi
  let F := fee (J N) (J L) (J A) Ω
  have hz : F Ω = (observed J Ω N A L).toReal := by
    simp only [F,fee,Form.conditional,Form.information,Read.Mix.direction_unit hΩ,
      hΩ,one_pow,one_mul,Blend.vacuum_reading _ hΩ,add_zero,sub_zero,observed,m.union]
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have hu := hb r hr 1 (one_mem _) (by
    rw [CStarRing.norm_one]; exact Real.one_le_exp (zero_le_one.trans hr)) hΩ
  rw [one_apply_eq_self] at hu
  rw [(w.prism (Window.tested hΩ ⟨Y,anti hS hy,rfl⟩)).reads h,hx,one_pow,one_mul,← hz]
  exact (abs_sub _ _).trans ((add_le_add (hb r hr Y hy hn hx) hu).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit
end
