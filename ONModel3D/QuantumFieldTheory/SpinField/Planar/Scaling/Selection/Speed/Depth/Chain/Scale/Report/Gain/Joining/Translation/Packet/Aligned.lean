module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.StartClose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Funded

/-! Fix the expansion order before choosing a cutoff. The same constants serve both physical volumes and all test locations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Real (log)
variable {N' L : ℕ} {τ γ : ℝ}

def Aligned (m : ℕ) (T : ℕ → Tilt A) :=
  ∀ k : ℕ, ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∀ l ≥ N,
    CommonBase (T N) (T l) (central m N 1) k (C * exp (-d*N))

def Count (H : ℝ) (p k L : ℕ) :=
  ∀ (G : Mesh Site) (R : Register Site) (S : Finset Site),
    G.Capacity (capacity H) → (R.current 0).card ≤ p → ∀ i ≤ k,
      ((Attach.starts G R S).filter (fun V => V.card ≤ i)).card ≤ L

theorem Count.seed (hc : Count H p k L) (hH : 0 ≤ H)
    (Z : Finset Site) (hp : M.card ≤ p) (m : ℕ) :
    ∀ i ≤ k, ((Attach.starts (grid Z hH) (seedRegister m M) Z).filter
      (fun V => V.card ≤ i)).card ≤ L :=
  hc _ _ _ (grid_capacity ..) (by rwa [seed_current])

def Space (m : ℕ) (H : ℝ) (k N n ℓ : ℕ) : Prop :=
  extent m H k n ≤ central m N 1 ∧
    ∀ l ≥ N, ∀ U, Interior m l U →
      Guard m H N k (envelope m H k n) U 1 (ℓ/4) ∧ contains (U 1) (extent m H k n)

theorem space_eventually (g : Geometry m H r u δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n, 8*n ≤ N → ∀ ℓ ≤ N, Space m H k N n ℓ := by
  filter_upwards [extent_central g k,guard_eventually g k,eventually_ge_atTop 4]
    with N hN hg h₀ n hn ℓ hℓ
  exact ⟨hN n hn 1 (by omega),hg n hn ℓ hℓ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
