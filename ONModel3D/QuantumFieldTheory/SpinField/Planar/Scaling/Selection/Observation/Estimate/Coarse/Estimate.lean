module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Simulation

/-! # Marked-window and clipping estimates at every admissible width -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology

variable {ν : Grid.Law} {α κ A K a D q d : ℝ} {k : ℕ}

/-- Clipping and marked-window estimates for any pair above the finest
report spacing. The angular report count stays fixed by m. -/
def Estimates (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (d : ℝ)
    (α κ A K a D q : ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (g : ℕ → ℝ),
    reportScale α κ m ≤ g m → g m ≤ τ → ∀ N : Nets, N.k = k → N.D = d →
    N.Scheduled g A n m → 6 * N.reach ≤ 2 * reportRadius g K A m →
    N.ClipSmall W ν false (depth A (g n)) a D q (depth A (g m)) ∧
    N.ClipSmall W ν true (depth A (g m)) a D q (depth A (g m)) ∧
    N.WallSmall W ν (2 * reportRadius g K A m) a D q (depth A (g m))

theorem estimates (W : Grid.Window) (he : Function.Even W.value)
    (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 < A) (hsize : κ * A * 3 < 1)
    (ha : 0 < a) (hD : 1 ≤ D) (hq : 0 ≤ q)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hplane : Planes ν α) (hsec : SectorBound ν W k d a D q) :
    Estimates ν W k d α κ A K (a/2/2) (jointCoefficient k W (2*D)) (q+37) := by
  obtain ⟨ℓ₀,M₀,hsec⟩ := hsec
  obtain ⟨τ,hτ,ht⟩ := depths hA M₀
  refine ⟨τ,hτ,?_⟩
  have hh := ready W hk hp hA hsize (half_pos ha).le
    (by linarith : 1 ≤ 2*D) hq
  filter_upwards [hp.length.eventually_ge_atTop (2*ℓ₀),schedule W hp hk hc hplane,hh]
    with m hℓ₀ hw hready n g hlow hu N hk' hd' hs hr
  obtain ⟨hn,hM,hpair⟩ := ht g n m hs.adjacent hu
  obtain ⟨hmod,hprice,hmin,hexp,hcount,hL⟩ :=
    hready g N hk' n hs hlow (hn.trans (hs.adjacent.depth_le hA.le))
  have hwide (b) : length (reportScale α κ) m / 2 ≤ N.length b := by
    obtain ⟨hl,_⟩ := lengths hs.adjacent hlow
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact hl.trans ((le_of_eq hs.fine.symm).trans (hs.comparable true b))
  have hsch (b) : Chain.Report.Schedule ν W N.k (N.length b) (angular m) (reportSize α m) := by
    rw [hk']
    exact hw _ (hwide b)
  let M := depth A (g m)
  let E := D * M ^ q * Real.exp (-(a * M))
  let r := 2 * reportRadius g K A m
  have hℓ (b) : ℓ₀ ≤ N.length b :=
    le_trans (by change 2*ℓ₀ ≤ length (reportScale α κ) m at hℓ₀; linarith only [hℓ₀]) (hwide b)
  have hsep : SectorAt ν W N.k N.D ℓ₀ M E := by
    rw [hk',hd']
    exact hsec M hM
  have hm := hs.one hA.le
  have hd (b) : M / 2 ≤ N.depth b ∧ N.depth b ≤ 4 * M :=
    ⟨(half_le_self (zero_le_one.trans hm)).trans (hs.depth_lower hA.le b),
      hs.depth_upper hA.le b⟩
  have hpatch := hsep N rfl rfl hs.comparable hℓ hd r hr
  obtain ⟨hx,hy⟩ := N.both_at W hs hA.le hsep hℓ hn hpair
  obtain ⟨hE,h₂,hroot⟩ := sector_scale hD ha.le hq hm
  have h₀ := N.inputAt_of_sector W hν hs.comparable hr hmin hE h₂ hsch hmod hexp hcount hpatch
  have hr' : 0 < r := by
    have hi : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
    have hj : 0 < N.reach := (Nat.cast_pos (α := ℝ)).mp (by linarith [N.width_four])
    exact (Nat.mul_pos (by decide : 0 < 6) hj).trans_le hr
  have hhf := N.pair_estimates W hν hs hA.le he hr hr' (hsch true) hprice hexp hcount
    (half_pos ha).le (by positivity : 0 ≤ 2 * D) hq hroot hL h₀ hx hy
  simpa only [hk'] using hhf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
