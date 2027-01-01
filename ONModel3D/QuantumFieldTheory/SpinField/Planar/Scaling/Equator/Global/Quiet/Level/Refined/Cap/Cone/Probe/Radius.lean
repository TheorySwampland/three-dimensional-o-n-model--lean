module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Continuity

/-! Continuity in modular time of the lifted physical probe on the
whole bounded interval, with room for a fourth inverse radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe

open Filter Set
open Real (exp log)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation expect expect_apply anti)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical (Stage Heats Heated radial unitRadial disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A D : VonNeumannAlgebra H} {P : Set H}
    {Ω x y z : H} {J C : Conjugation H} {l : Flow (Motion H)}
    {p : ℝ → H →L[ℂ] H} {r t K B d ε : ℝ} {N : ℕ}

open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (disk)
open Boost.Collar (gap)

variable {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    (hs : Space G T V) (h : Speed G T) (hd : ∀ a, M (disc a) = disk G a)
    (S : Stage M D P G.vacuum J C l p) (q : Reading (M (disc 1)) G.vacuum J l p)
local notation "D₁" => M (disc 1)
local notation "D₀" => radial J l p

include hs h hd S

theorem continuous (hΩ : ‖G.vacuum‖ = 1) (hK : 0 ≤ K) (hr : r ∈ Ioc (0:ℝ) 1)
    (ha : ((r*r)*(r*r))⁻¹ ≤ 1+gap K) (hB : 0 ≤ B) (hd' : 0 ≤ d) (hN : 2*d+2 ≤ N)
    {X : ℕ → Row.self (M (disc 1))} {Y : ℕ → Row.self (M (disc 1)).commutant}
    (hp : ∀ n : ℕ, Filtered.Collar.Pair (M := M) q (X n) (Y n) z
      (B*level n^d) (B*level n^(d-(N:ℝ)))) :
    ContinuousOn (fun t => inverse J l p r ((unitary (standard q.disk.1 q.disk.2)) (-t) z)) (Icc (-(K+2)) (K+2)) := by
  have hc : Continuous (fun t => (unitary (standard q.disk.1 q.disk.2)) (-t) z) :=
    (motion_continuous (standard q.disk.1 q.disk.2) z).comp continuous_neg
  refine continuity S.heats hr (B := B*2^d + fee B d) hc.continuousOn ?_
  intro t ht
  obtain ⟨hi,hn,_⟩ := lift hs h hd S q hΩ hK (abs_le.mpr ht) (product hr) ha hB hd' hN hp
  exact ⟨hi,hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
