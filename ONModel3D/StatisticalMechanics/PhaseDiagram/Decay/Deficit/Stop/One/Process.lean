module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Mixed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Outcome
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Ascend

/-! The vector-valued martingale differences and the drift of a frozen column on the stopped
law, positive/single.md (5). The time of its last observation is part of each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Report (Record Known)
open Walk (Entry)
open scoped Classical

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J : ℕ}
  {T : Walk μ K} {S : Low.Stop T}

/-- One scalar reading and the signal decomposition on its tree. -/
structure Column (S : Low.Stop T) (V : Type) where
  Q : V → Ω → ℝ
  F : Ω → ℝ
  site : Fin K → V
  γ : Fin K → Record K → ℝ
  v : Fin K → Record K → Ω → ℝ
  hQ : ∀ x, Walk.Tame μ (Q x)
  hF : Walk.Tame μ F
  bounded : ∀ ω, |F ω| ≤ 1
  gain : ∀ k ξ, 0 ≤ γ k ξ
  hv : ∀ k ξ, Walk.Tame μ (v k ξ)
  raw : ∀ k ξ ω, T.raw k ξ ω = γ k ξ * Q (site k) ω
  signal : ∀ k ξ ω, T.signal k ξ ω = T.raw k ξ ω + v k ξ ω

namespace Column

variable (B : Column S V)

/-- The column at a time, stopped before any endpoint restrictions. -/
def read (k : ℕ) (ξ : Record K) : Entry V → ℝ :=
  T.single B.Q B.F (min k (S.time ξ)) ξ

def gainAt (k : Fin K) (ξ : Record K) : ℝ :=
  Low.upTo (S.time ξ) k (T.riseGain k ξ (B.γ k ξ))

def glow (k : Fin K) (ξ : Record K) (a : Entry V) : ℝ :=
  Low.upTo (S.time ξ) k (T.glow B.Q B.F k ξ a)

def residual (k : Fin K) (ξ : Record K) (a : Entry V) : ℝ :=
  Low.upTo (S.time ξ) k (T.lowGlow B.Q B.F k ξ (B.v k ξ) a)

def shock (k : Fin K) (ξ : Record K) (a : Entry V) : ℝ := S.chance.noise k ξ * B.glow k ξ a

def drift (k : Fin K) (ξ : Record K) (a : Entry V) : ℝ :=
  Low.upTo (S.time ξ) k (T.trail B.Q B.F (S.chance.noise k ξ) k ξ a)

theorem signal_eq (k : Fin K) (ξ : Record K) (ω : Ω) :
    T.signal k ξ ω = B.γ k ξ * B.Q (B.site k) ω + B.v k ξ ω := by
  rw [B.signal,B.raw]

theorem read_perm (k : ℕ) (ξ : Record K) (r : ℕ) (π : Equiv.Perm (Fin r)) (x : Fin r → V) :
    B.read k ξ ⟨r,x ∘ π⟩ = B.read k ξ ⟨r,x⟩ :=
  T.single_perm _ _ _ _ _ _ _

theorem gainAt_le {τ : ℝ} {m : ℕ} (hτ : 0 ≤ τ) (k : Fin K) (ξ : Record K)
    (hγ : B.γ k ξ ^ 2 ≤ τ/m) :
    0 ≤ B.gainAt k ξ ∧ B.gainAt k ξ ^ 2 ≤ (4*τ)/m := by
  rw [gainAt]
  by_cases hl : k.val < S.time ξ
  · rw [Low.upTo_of_lt hl]
    obtain ⟨h₁,h₂⟩ := Walk.riseGain_le (S.small ξ k hl) (B.gain k ξ)
    refine ⟨h₁,(pow_le_pow_left₀ h₁ h₂ 2).trans ?_⟩
    rw [mul_pow,mul_div_assoc]
    linarith
  · rw [Low.upTo_of_ge hl,zero_pow two_ne_zero]
    exact ⟨le_rfl,by positivity⟩

theorem glow_eq (k : Fin K) (ξ : Record K) (a : Entry V) :
    B.glow k ξ a =
      B.gainAt k ξ * B.read k ξ (Walk.prepend (B.site k) a) + B.residual k ξ a := by
  rw [glow,read,gainAt,residual]
  by_cases hl : k.val < S.time ξ
  · simp only [Low.upTo_of_lt hl,min_eq_left hl.le]
    exact T.glow_rise B.hQ B.hF (B.hv k ξ) (S.mass_ne hl.le) (B.signal_eq k ξ) a
  · simp only [Low.upTo_of_ge hl,zero_mul,add_zero]

theorem known_glow (k : Fin K) : Known k.val (B.glow k) := by
  intro ξ η h
  funext a
  simp only [glow,Low.upTo,S.known _ ξ η h,T.known_glow B.Q B.F k ξ η h]

theorem step (k : Fin K) (ξ : Record K) (a : Entry V) :
    B.read (k.val+1) ξ a - B.read k ξ a = B.shock k ξ a + B.drift k ξ a := by
  rw [read,read,shock,glow,drift]
  by_cases hl : k.val < S.time ξ
  · rw [min_eq_left hl,min_eq_left hl.le,Low.upTo_of_lt hl,Low.upTo_of_lt hl]
    exact T.single_step _ _ _ _ _ _
  · have h := not_lt.mp hl
    rw [min_eq_right (h.trans (Nat.le_succ _)),min_eq_right h,Low.upTo_of_ge hl,Low.upTo_of_ge hl]
    ring

variable (c : Cell J K V → ℝ)

/-- The column as a vector in the space of rows with their endpoints. -/
def path := Report.vector Report.final c Report.table B.read

/-- The vector martingale difference. -/
def noise := Report.shift Report.final c Report.table B.shock

/-- The vector drift. -/
def trail := Report.shift Report.final c Report.table B.drift

variable [Fintype V]

omit [Fintype V] in
theorem path_eq (ξ : Record K) {k : ℕ} (hk : k ≤ K) :
    B.path c k ξ = B.path c 0 ξ +
      (Report.partialSum (B.noise c) k ξ + Report.partialSum (B.trail c) k ξ) :=
  Report.vector_eq Report.final c Report.table B.step ξ hk

theorem difference : Report.Difference S.chance.tree.weight (B.noise c) :=
  Report.shift_difference Report.final c Report.table rfl S.chance.is_noise B.known_glow

omit [Fintype V] in
theorem halted {act : ℕ → Record K → Prop} (ht : ∀ ξ, S.time ξ = Schatten.clock act K ξ)
    {k : ℕ} (hk : k ≤ K) (ξ : Record K) :
    B.path c k ξ = Report.vector Report.final c Report.table
      (Schatten.halted act (T.single B.Q B.F)) k ξ := by
  ext a
  simp only [path,Report.vector,read,ht,Schatten.halted,
    Joint.clock_eq_min ((min_le_left k (Report.final a)).trans hk)]

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
