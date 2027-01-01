module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Result

/-! Transport both preparations by negative modular time. Their
common inversion relation is retained at the two normalized radii. -/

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

theorem pair (hK : 0 ≤ K) (ht : |t| ≤ K+2) (hr : r ∈ Ioc (0:ℝ) 1)
    (ha : r⁻¹ ≤ 1+gap K) {X : Row.self D₁} {Y : Row.self (D₁).commutant}
    (hp : Filtered.Collar.Pair (M := M) q X Y z B ε) :
    ∃ X' Y', Placed q r t X Y X' Y' := by
  have ht' : |-t| ≤ K+2 := by rwa [abs_neg]
  obtain ⟨hi,ho⟩ := Boost.collar_test hs h hd q.disk.1 q.disk.2 hK ht' hp.inside hp.outside
  obtain ⟨h₁,h₂⟩ := margin hK hr ha
  have hm := inside S hr.1 (S.round.mono _ _ h₁ h₂ hi)
  have hn := outside S hr.1 (anti (S.round.mono _ _ (inv_pos.mpr hr.1) ha) ho)
  have hv (a : ℝ) : (l a * (unitary (standard q.disk.1 q.disk.2)) (-t)) G.vacuum = G.vacuum := by
    change l a ((unitary (standard q.disk.1 q.disk.2)) (-t) G.vacuum) = _
    rw [unitary_vacuum,S.fixed]
  obtain ⟨X',hx,hx',hc,hb⟩ := place (hv (log r⁻¹)) X hm hp.centerX
  obtain ⟨Y',hy,hy',hc',hb'⟩ := place (hv (log r)) Y hn hp.centerY
  refine ⟨X',Y',hx,hy,hx',hy',hc,hc',hb,hb',?_⟩
  exact reflection q S X X' Y Y' hp.mirror (r := r) (t := t) hx' hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
