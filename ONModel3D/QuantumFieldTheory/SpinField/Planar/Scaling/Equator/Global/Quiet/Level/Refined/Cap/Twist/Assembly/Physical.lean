module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Vacuum.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Physical window theorem. One choice of the base resolution
and price works at every rapidity and depth. The two auxiliary
pairs are prescribed by the consumer, while the common aperture
and mesh time are selected from the actual circular supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Filter
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation conjugate conjugate_mono)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.Sweep (PlanarRigid)
open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Read.Dyadic (Regional Detects)
open Loop.Time

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H} {U : Motion H}
    {M : Set ℂ → VonNeumannAlgebra H} {L D : VonNeumannAlgebra H} {P : Set H}
    {J C : Conjugation H} {r : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {m : H →L[ℂ] H} {K₀ : Submodule ℂ H}
    {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {u κ t σ d e : ℝ} {k N j : ℕ}

local notation "D₀" => planeNet G.net
local notation "p₀" => Fan.radius u 1
local notation "q₀" => Fan.radius u 2

variable [TopologicalSpace.SeparableSpace H] [K₀.HasOrthogonalProjection]

variable (S : Space G T V) (h : Speed G T) (K : Kinematics G)
    (g : Stage M L P G.vacuum J C r p)
    (a : Heated M L P C (unitRadial J r p) m)
    (q : Reading (M (disc 1)) G.vacuum J r p)

include S K g a in
theorem physical (source : Lower.Source G τ V₁) (hc : Corner.Circles G)
    (hΩ : ‖G.vacuum‖ = 1) (hf : ExteriorFinite G.vacuum D₀)
    (hu : M (disc 1) = disk G 1) (hd : 0 < d) (hdil : Cell.Dilates G)
    (hv : Detects D₀ G.vacuum) (hr : Rim.Small G) (hg : Regional G)
    (ht : PlanarRigid G.vacuum D₀) (f : Reservoir.Charts D₀ G.vacuum U K₀ e) :
    ∃ k : ℕ, 0 < k ∧ Fan.width k 0 ≤ 1/10000 ∧ ∃ A : ℝ, 0 < A ∧
      ∀ {N : ℕ} {u σ κ : ℝ} {δ i o R : Bool → ℝ},
      Fan.Height k N (1/16) u → |σ| = 1 →
      (∀ b, Pair D₀ κ 0 (radius u b) (δ b) (i b) (o b)) →
      (∀ b, o b ≤ radius u b + u/1024) → (∀ b, o b < R b) →
      Preserves K₀ (Sheet.normalize h V σ u k) k N →
      ∀ (h₀ : ∀ b, Cyclic (D₀ (ball 0 (R b))) G.vacuum)
        (v₀ : ∀ b, Cyclic (D₀ (ball 0 (R b))).commutant G.vacuum),
      Table D₀ K₀ q (Sheet.normalize h V σ u k) k N u d (A * Log.loss u 30) κ i o R h₀ v₀ := by
  have net := Mesh.physical source hc hΩ hf hv
  obtain ⟨ε,B,hε,hB,h₁⟩ := Fence.uniform net f hc hg hdil ht
  obtain ⟨η,A,hη,hA,h₂⟩ := Vacuum.physical S h K g a q hc net.net hΩ hu hd hdil hv hr
    (show (1:ℝ)/16 ∈ Ioc (0:ℝ) (1/16) from ⟨by norm_num,le_rfl⟩)
  obtain ⟨k,hk,hw⟩ := resolve (lt_min hε hη) (by norm_num [Fence.span] : 0 < Fence.span)
  refine ⟨k,hk.positive,hk.small,A+2*B+1,by positivity,?_⟩
  intro N u σ κ δ i o R hh hs hp ho hR hK h₀ v₀
  have roots : Union.Roots D₀ κ (Fan.radius u 1) (Fan.radius u 2) u δ i o R := ⟨hp,ho,hR⟩
  obtain ⟨t,a₀,m₀,w,g₀⟩ := hk.choose source hdil hh roots
  obtain ⟨hε',hη'⟩ := le_min_iff.mp hw
  have hl := (hk.size hh).2.trans_le hε'
  refine measured source hdil net hc hg ht f q h₁ hl (by linarith only [hA])
    w g₀ roots h₀ v₀ (reduces f q.disk.1 q.disk.2 hu) hK
    (fun j => Sheet.normalize_vacuum S h _ _ _ _ j)
    (normalize S h K hc net.net hs hu hk g₀.toLayout) ?_
  intro n hn j hj
  have hb := h₂ hη' w.toSetting hs hn hj
  have h₃ := (Fan.relative_mem N n).1
  exact hb.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hB]) (by unfold Log.loss; positivity)) (Real.rpow_nonneg h₃.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
