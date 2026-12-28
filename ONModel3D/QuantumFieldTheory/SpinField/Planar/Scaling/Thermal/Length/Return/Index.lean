module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Path

/-! A single mesh tail underlies both point readings and the limit
of charge packets. The first coordinate of a stage gives the width,
the second chooses the original mesh and its free spin state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation QFTInfra.WightmanAxiom
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage Cycle reading unitReading Priced)
open Collision.Ring (Gauge)
open Cloud (Stage Close points)
open Replica.Free (Dose)
open scoped Topology

def kernel (U : Tail) (ν : Path) (z : UnitFn) {k l : ℕ} (x : Fin k → Point 2)
    (y : Fin l → Point 2) : ℝ := limUnder (U.val : Filter ℕ) (fun n => Spot.canonical (ν n) z x y n)

def list (U : Tail) (ν : Path) (z : UnitFn) (P N : List (Point 2)) : ℝ :=
  kernel U ν z P.get N.get

theorem list_ofFn (U : Tail) (ν : Path) (z : UnitFn) {k l : ℕ}
    (x : Fin k → Point 2) (y : Fin l → Point 2) :
    list U ν z (List.ofFn x) (List.ofFn y) = kernel U ν z x y := by
  let T := Σ n : ℕ, Fin n → Point 2
  let F : T → T → ℝ := fun a b => kernel U ν z a.2 b.2
  have he {m : ℕ} (u : Fin m → Point 2) :
      (⟨(List.ofFn u).length, (List.ofFn u).get⟩ : T) = ⟨m,u⟩ :=
    Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn u i)
  unfold list
  have h := congrArg₂ F (he x) (he y)
  dsimp only [F] at h
  exact h

def Estimate (U : Tail) (ν : Path) (z : UnitFn) (X Y : List (Point 2)) (c ε : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ P N, (P ++ N).Nodup → Close δ P X → Close δ N Y →
    |list U ν z P N - c| ≤ ε

def Readout (U : Tail) (ν : Path) (z : UnitFn) (X Y : List (Point 2)) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Estimate U ν z X Y c ε

def coeff (U : Tail) (ν : Path) (z : UnitFn) (P N : Stage → List Dose) :=
  limUnder (stage U : Filter Stage) (fun p => Cloud.value (ν p.2) z P N p)

def joint (U : Tail) (ν : Path) (z : UnitFn) (X Y : List (Point 2)) : ℝ :=
  coeff U ν z (points X) (points Y)

def ReturnsWith (U : Tail) (ν : Path) (z : UnitFn) (μ : FieldLaw 2)
    (g : ℝ → ℝ) (L : Filter ℝ) :=
  ∀ (k : ℕ) {x y : Point 2}, x ≠ y → ∀ {ε : ℝ}, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in L, ∀ P N : Fin k → Point 2,
      (List.ofFn P ++ List.ofFn N).Nodup →
      (∀ i, dist (P i) (r • x) < r * δ) → (∀ i, dist (N i) (r • y) < r * δ) →
      |list U ν z (List.ofFn P) (List.ofFn N) - g r ^ k * reading μ k x y| ≤
        g r ^ k * ε

structure Snapshot (ν : Path) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2)
    (U : Tail) : Prop extends SeparatedBound ν z U where
  raw : IsRawField S
  limit : HasFieldLimit (U.val : Filter ℕ) (lawAt ν S z) μ
  reconstructs : ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W
  regular : FirstZero.RegularLaw μ

structure SampleAt (ν : Path) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2)
    (Γ : Gauge) (U : Tail) : Prop extends Snapshot ν S z μ U where
  control : Control ν z Γ
  along : (U.val : Filter ℕ) ≤ Γ.net
  pair : ∀ {x y : Point 2}, x ≠ y → Γ.kernel x y = reading μ 1 x y
  first : unitReading μ 1 = 1

structure SelectedAt (ν : Path) (S : LatticeFamily) (z : UnitFn)
    (μ : FieldLaw 2) (Γ : Gauge) (q : Cycle) : Prop extends SampleAt ν S z μ Γ q.main where
  strict : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
    fourthCumulant μ e f < 0
  inner : ReturnsWith q.main ν z μ Γ.radial (q.radial : Filter ℝ)
  outer : ReturnsWith q.main ν z μ Γ.radial q.far
  inward : Priced Γ (q.radial : Filter ℝ)
  outward : Priced Γ q.far
  distant : Tendsto Γ.radial atTop (𝓝 0)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {U : Tail} {Γ : Gauge}

theorem Snapshot.realized (h : Snapshot ν S z μ U) : Realized ν S z μ U :=
  ⟨h.toSeparatedBound,h.raw,h.limit⟩

theorem Snapshot.tendsto (h : Snapshot ν S z μ U) (f g : List RealTest) :
    Tendsto (fun j => moment (lawAt ν S z j) f g) (U.val : Filter ℕ) (𝓝 (moment μ f g)) :=
  h.realized.tendsto f g

theorem SampleAt.tip (h : SampleAt ν S z μ Γ U) :
    Γ.kernel 0 Pole.tip = 1 := (h.pair Pole.tip_ne_zero.symm).trans h.first

theorem SampleAt.unit (h : SampleAt ν S z μ Γ U) : Γ.radial 1 = 1 := by
  have ht := h.tip
  unfold Ring.Gauge.kernel at ht
  have he : Interaction.radius (0-Pole.tip) = 1 := by
    rw [zero_sub]
    simp [Interaction.radius,Pole.tip_coord]
  rwa [he] at ht

theorem SampleAt.stage (h : SampleAt ν S z μ Γ U) :
    Tendsto Prod.snd (FirstZero.Orbit.stage U : Filter Cloud.Stage) Γ.net :=
  ((tendsto_snd.mono_left curry_le_prod).mono_left (FirstZero.Orbit.stage_le U)).mono_right h.along

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
end
