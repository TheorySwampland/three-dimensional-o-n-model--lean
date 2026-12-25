module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Act

/-! Row kernels on cells and the gain of high frequencies in front of a mirror, module 六 of
research/phase-diagram/work/deficit.md, slow/fine.md (1), (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+}

/-- The sites of the cell of the side `d` which contains `x`, with the parity of `x`. The grid
starts at `o`. -/
def cell (o : Site) (d : ℕ) (x : Site) : Finset Site :=
  (Finset.Icc (fun c => o c + d * ((x c - o c) / d)) fun c => o c + d * ((x c - o c) / d) + (d - 1)).filter
    fun y => ∀ c, y c % 2 = x c % 2

/-- A row kernel on the cells of the side `d`: a multiple zero or one of the identity and a part
bounded by the volume of the cell. -/
structure Local (o : Site) (d : ℕ) (b : ℝ) (H : Site → Site → ℝ) : Prop where
  side : 1 ≤ d
  support : ∀ x y, H x y ≠ 0 → y ∈ cell o d x
  bound : ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ ∀ x y, |H x y - if x = y then a else 0| ≤ b / (d:ℝ) ^ 3

/-- A row kernel which removes the polynomials with all degrees below `k` on every cell. -/
structure High (o : Site) (d k : ℕ) (b : ℝ) (H : Site → Site → ℝ) : Prop extends Local o d b H where
  kill : ∀ (x : Site) (e : Fin 3 → ℕ), (∀ c, e c < k) →
    ∑ y ∈ cell o d x, H x y * ∏ c, (y c : ℝ) ^ e c = 0

/-- A symmetric projection onto the polynomials with all degrees below `k` on every cell. -/
structure Low (o : Site) (d k : ℕ) (b : ℝ) (H : Site → Site → ℝ) : Prop where
  side : 1 ≤ d
  support : ∀ x y, H x y ≠ 0 → y ∈ cell o d x
  bound : ∀ x y, |H x y| ≤ b / (d:ℝ) ^ 3
  symmetric : ∀ x y, H x y = H y x
  square : ∀ x y, ∑ z ∈ cell o d x, H x z * H z y = H x y
  keep : ∀ (x : Site) (e : Fin 3 → ℕ), (∀ c, e c < k) →
    ∑ y ∈ cell o d x, H x y * ∏ c, (y c : ℝ) ^ e c = ∏ c, (x c : ℝ) ^ e c

/-- One row kernel in every slot of a table. -/
def rows {r : ℕ} (o : Fin r → Site) (d : Fin r → ℕ) (H : Fin r → Site → Site → ℝ)
    (T : (Fin r → Site) → ℝ) (y : Fin r → Site) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun i => cell (o i) (d i) (y i), (∏ i, H i (y i) (x i)) * T x

/-- The scaled amplitudes at all sites. -/
def signalAt (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (x : Site)
    (σ : SpinConfiguration N) : ℝ := amp i j x σ / Real.sqrt (unit i j ν R)

/-- The Appell table without a report. -/
def appellAt (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) {r : ℕ}
    (x : Fin r → Site) : SpinConfiguration N → ℝ :=
  Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x

/-- The Appell table, predicted by the spins on and behind the mirror `p`. -/
def appellPast (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (p : ℤ) {r : ℕ}
    (x : Fin r → Site) : SpinConfiguration N → ℝ :=
  MeasureTheory.condExp (past N p) ν.toMeasure (appellAt i j ν R x)

/-- The sites at a depth between `g` and `h` in front of the mirror `p`, in a box of the
radius `2 * R`. -/
def front₀ (p : ℤ) (g h R : ℕ) : Finset Site :=
  Finset.Icc ![p + g, -(2*R:ℤ), -(2*R:ℤ)] ![p + h, (2*R:ℤ), (2*R:ℤ)]

/-- The moment norm of the square sum of a random table over finite sets of sites. -/
def squareNorm (ν : ProbabilityMeasure (SpinConfiguration N)) (q : ℕ) {r : ℕ}
    (S : Fin r → Finset Site) (T : (Fin r → Site) → SpinConfiguration N → ℝ) : ℝ :=
  (∫ σ, Real.sqrt (∑ y ∈ Fintype.piFinset S, T y σ ^ 2) ^ q ∂ν.toMeasure) ^ (1/(q:ℝ))

/-- High frequencies in some slots of a table of any order in the full box, slow/fine.md (1)
with a rough constant. The gain `c` does not depend on the moment `q`. -/
def FineCoarse (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > (0:ℝ), ∃ k₀ : ℕ, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ b : ℝ, ∀ k ≥ k₀, ∀ q : ℕ, 2 ≤ q →
    ∃ B : ℝ, ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R => ∀ g : ℕ, 1 ≤ g → g ≤ R → ∀ (p : ℤ) (o : Site),
      ∀ r ≥ 1, ∀ (D : Finset (Fin r)) (d : Fin r → ℕ) (H : Fin r → Site → Site → ℝ),
        (∀ a ∈ D, High o (d a) k b (H a) ∧ 8 * d a ≤ g) →
          (∀ a ∉ D, d a = 1 ∧ H a = fun x y => if x = y then 1 else 0) →
            squareNorm ν q (fun _ => front₀ p g R R) (fun y σ => rows (fun _ => o) d H
              (fun x => appellPast i j ν R p x σ) y) ≤
                (C * r * (R/g:ℝ))^(B*r) * ∏ a ∈ D, ((d a:ℝ)/R)^c

/-- High frequencies in all slots of a table of the first or second order in a layer of the
depth `W`. The loss is a small power of the relative depth. -/
def FineLow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > (0:ℝ), ∃ k₀ : ℕ, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ b : ℝ, ∀ k ≥ k₀, ∀ q : ℕ, 2 ≤ q →
    ∃ B : ℝ, ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R => ∀ g W : ℕ, 1 ≤ g → g ≤ W → W ≤ R →
      ∀ (p : ℤ) (o : Site) (r : ℕ), r = 1 ∨ r = 2 → ∀ (d : Fin r → ℕ) (H : Fin r → Site → Site → ℝ),
        (∀ a, High o (d a) k b (H a) ∧ 8 * d a ≤ g) →
          squareNorm ν q (fun _ => front₀ p g (4*W) R) (fun y σ => rows (fun _ => o) d H
            (fun x => appellPast i j ν R p x σ) y) ≤
              C * (W/g:ℝ)^B * (R/W:ℝ)^(2*η*r) * ∏ a, ((d a:ℝ)/W)^c

/-- High frequencies in the cumulants without a report, as operators between any two groups of
slots, slow/fine.md (2). -/
def FineZero (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > (0:ℝ), ∃ B : ℝ, ∃ k₀ : ℕ, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ b : ℝ, ∀ k ≥ k₀, ∃ C ≥ (1:ℝ),
    Late i j ν η C₀ fun R => ∀ (o : Site) (p : ℤ), ∀ r ≥ 2, ∀ (D : Finset (Fin r)) (d : Fin r → ℕ)
      (H : Fin r → Site → Site → ℝ), (∀ a ∈ D, High o (d a) k b (H a) ∧ d a ≤ R) →
        (∀ a ∉ D, d a = 1 ∧ H a = fun x y => if x = y then 1 else 0) →
          ∀ (s : Fin r → Prop) [DecidablePred s], (∃ a, s a) → (∃ a, ¬ s a) →
            Table.Partition.Bound (Table.Partition.bend s fun y : Fin r → ↥(front₀ p 0 R R) =>
              rows (fun _ => o) d H (Tensor.joint (state ν.toMeasure) (signalAt i j ν R)) fun a => (y a).val)
                ((C*r)^(B*r) * ∏ a ∈ D, ((d a:ℝ)/R)^c)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
