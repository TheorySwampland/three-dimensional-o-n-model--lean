module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition

/-! Discrete estimates for xy-cft/endpoint/fusion.md (3)–(5). The three
sampling sets are fixed before choosing their points. The charge bound
allows either order of the ordinary endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open Filter MeasureTheory NonGaussian Bridge StatisticalMechanics.PhaseDiagram
open XY (evaluation)

def far (R : ℕ) : Site := Pi.single 0 (4 * (R : ℤ))

def H (ν : State) (x u v : Site) : ℝ := fourPoint ν x x u v

/-- The six-point moment with a fixed order of the ordinary legs. -/
def excess (ν : State) (x u v y : Site) : ℝ :=
  Dipole.mixed ν x y v u / 4 - twoPoint ν (v-u) * (fourPoint ν x x y y / 2)

def unit (ν : State) (r R : ℕ) : ℝ := A ν r * B ν R / A ν R

/-- The balanced charge with two ordinary and four double insertions. -/
def triple (ν : State) (x u v y z w : Site) : ℝ :=
  Dipole.corr ν (((evaluation x * evaluation z) / (evaluation y * evaluation w)) ^ 2 *
    (evaluation v / evaluation u))

/-- The points of Y stay apart from the two ordinary endpoints. -/
structure Apart (r : ℕ) (δ : ℝ) (u v : Site) (Y : Finset Site) : Prop where
  left : u ∈ box (5*r/2)
  right : v ∈ box (5*r/2)
  near : Y ⊆ box r
  gap : δ * r ≤ dist u v
  gapLeft : ∀ y ∈ Y, δ * r ≤ dist u y
  gapRight : ∀ y ∈ Y, δ * r ≤ dist v y

def Charges (ν : State) (x u v : Site) (Y : Finset Site) (r : ℕ) (L : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ r →
    ∀ y ∈ Y, ∀ z ∈ Y, ∀ w ∈ Y, (l : ℝ) ≤ dist y z → (l : ℝ) ≤ dist y w →
    (l : ℝ) ≤ dist z w → triple ν x u v y z w ≤ L * ((l:ℝ)^(-(7/4:ℝ)))^3

/-- A law recording the three near visits after weighting by the far mark.
The approximation error is only used in passing to the free state. -/
def Exposure (ν : State) : Prop :=
  ∀ (x u v : Site) (Y : Finset Site) (r : ℕ) (L : ℝ), 0 ≤ L →
    Charges ν x u v Y r L → Charges ν x v u Y r L →
    ∀ ε : ℝ, 0 < ε → ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (μ : Measure Ω) (_ : IsFiniteMeasure μ) (w : Site → Ω → ℝ),
      μ.real Set.univ ≤ H ν x u v ∧
      (∀ y ∈ Y, excess ν x u v y ≤ (∫ s, w y s ∂μ) + ε) ∧
      NearLeg.MarkedLaw μ w Y 3 r (7/4) (max L (H ν x u v))

def TripleBound (ν : State) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 0 < D ∧ ∀ᶠ i : ℕ in atTop,
    ∀ j : ℕ, i+2 ≤ j → Good ν C i j → ∀ u v Y, Apart (2^i) δ u v Y →
      Charges ν (far (2^j)) u v Y (2^i)
        (D * (A ν (2^j) * B ν (2^j)) * (((2:ℝ)^i)^(7/4:ℝ) * unit ν (2^i) (2^j))^3)

/-- Three boxes of comparable volume and a positive background for every
triple, keeping the two ordinary labels in the exchange error. -/
def PatchBound (ν : State) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ δ c D : ℝ, 0 < δ ∧ 0 < c ∧ 0 < D ∧ ∀ᶠ i : ℕ in atTop,
    ∀ j : ℕ, i+2 ≤ j → Good ν C i j →
      ∃ U V Y : Finset Site,
        δ * ((2:ℝ)^i)^3 ≤ U.card ∧ δ * ((2:ℝ)^i)^3 ≤ V.card ∧
        δ * ((2:ℝ)^i)^3 ≤ Y.card ∧
        ∀ u ∈ U, ∀ v ∈ V, Apart (2^i) δ u v Y ∧
          ∀ y ∈ Y, c * (A ν (2^i) * B ν (2^j)^2) ≤
            excess ν (far (2^j)) u v y +
              D * unit ν (2^i) (2^j) * H ν (far (2^j)) y u

def ChargesAt (ρ : Slope) (ν : State) (x u v : Site) (Y : Finset Site) (r : ℕ) (L : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ r →
    ∀ y ∈ Y, ∀ z ∈ Y, ∀ w ∈ Y, (l : ℝ) ≤ dist y z → (l : ℝ) ≤ dist y w →
    (l : ℝ) ≤ dist z w → triple ν x u v y z w ≤ L * ((l:ℝ)^(-(ρ.val:ℝ)))^3

/-- A law recording the three near visits after weighting by the far mark.
The approximation error is only used in passing to the free state. -/
def ExposureAt (ρ : Slope) (ν : State) : Prop :=
  ∀ (x u v : Site) (Y : Finset Site) (r : ℕ) (L : ℝ), 0 ≤ L →
    ChargesAt ρ ν x u v Y r L → ChargesAt ρ ν x v u Y r L →
    ∀ ε : ℝ, 0 < ε → ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (μ : Measure Ω) (_ : IsFiniteMeasure μ) (w : Site → Ω → ℝ),
      μ.real Set.univ ≤ H ν x u v ∧
      (∀ y ∈ Y, excess ν x u v y ≤ (∫ s, w y s ∂μ) + ε) ∧
      NearLeg.MarkedLaw μ w Y 3 r (ρ.val) (max L (H ν x u v))

def TripleBoundAt (ρ : Slope) (ν : State) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 0 < D ∧ ∀ᶠ i : ℕ in atTop,
    ∀ j : ℕ, i+2 ≤ j → GoodAt ρ ν C i j → ∀ u v Y, Apart (2^i) δ u v Y →
      ChargesAt ρ ν (far (2^j)) u v Y (2^i)
        (D * (A ν (2^j) * B ν (2^j)) * (((2:ℝ)^i)^(ρ.val:ℝ) * unit ν (2^i) (2^j))^3)

/-- Three boxes of comparable volume and a positive background for every
triple, keeping the two ordinary labels in the exchange error. -/
def PatchBoundAt (ρ : Slope) (ν : State) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ δ c D : ℝ, 0 < δ ∧ 0 < c ∧ 0 < D ∧ ∀ᶠ i : ℕ in atTop,
    ∀ j : ℕ, i+2 ≤ j → GoodAt ρ ν C i j →
      ∃ U V Y : Finset Site,
        δ * ((2:ℝ)^i)^3 ≤ U.card ∧ δ * ((2:ℝ)^i)^3 ≤ V.card ∧
        δ * ((2:ℝ)^i)^3 ≤ Y.card ∧
        ∀ u ∈ U, ∀ v ∈ V, Apart (2^i) δ u v Y ∧
          ∀ y ∈ Y, c * (A ν (2^i) * B ν (2^j)^2) ≤
            excess ν (far (2^j)) u v y +
              D * unit ν (2^i) (2^j) * H ν (far (2^j)) y u

/-- Reflection Cauchy–Schwarz on the same two-component window. -/
def Reflection (ν : State) : Prop :=
  ∀ r R : ℕ, 0 < r → 4*r ≤ R → ∀ w, Window r w →
    (∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), H ν (far R) u v)^2 ≤
      ((r:ℝ)^6 * B ν R)^2 * M ν r R w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
end
