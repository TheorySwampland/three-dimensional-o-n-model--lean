module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Inside

/-! The common physical reading has a reducing magnetic sector.
The fixed base resolution ensures every enlarged terminal disk
moves inside that same reading. -/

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

theorem reduces (f : Reservoir.Charts D₀ G.vacuum U K₀ e)
    (u₀ : Cyclic D G.vacuum) (v₀ : Cyclic D.commutant G.vacuum)
    (h : D = disk G 1) : Nest.Reduces u₀ v₀ K₀ := by
  have he : D = D₀ (ball 0 1) := h.trans (Timelike.disk_one G).symm
  subst he
  exact Nest.reduces f 0 one_pos u₀ v₀

theorem normalize (S : Space G T V) (h : Speed G T) (K : Kinematics G)
    (hc : Corner.Circles G) (hm : Seamless D₀)
    (hs : |σ| = 1) (hu : D = disk G 1) (r : Resolution k Fence.span)
    (g : Fence.Layout k N p₀ q₀ u t κ) (j : ℕ) :
    conjugate (Sheet.normalize h V σ u k N j)
      (D₀ (Fence.enlarged k N q₀ u t j)) ≤ D := by
  rw [hu]
  have hi := g.basis.frame (j := j) g.index r.broad
  exact (conjugate_mono _ (hm.planar.isotone hi)).trans
    (Sheet.normalize_support K S h hc hm hs g.basis.positive r.positive N j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
