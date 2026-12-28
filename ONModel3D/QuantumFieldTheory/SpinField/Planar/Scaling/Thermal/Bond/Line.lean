module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Strong

/-! The same continuum scalar at every radius. A single displacement
fixes its two-point normalization. No lattice amplitudes or decay
exponent are specified in this datum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

/-- Unit sphere representative at radius a/4. Only scalar products of
continuum magnetic observables enter here. The last identity compares
two disjoint spheres with the nested pair given by radial reflection. -/
structure Line (Q : FieldLaw 2) where
  sphere : ℝ → Magnetic Q
  unit : ∀ {a}, 0 < a → ‖sphere a‖ = 1
  positive : ∀ {b : ℝ}, 1 ≤ b → 0 < ⟪sphere 1, sphere b⟫_ℝ
  homogeneous : ∀ {a b t : ℝ}, 0 < a → 0 < b → 0 < t →
    ⟪sphere (a*t), sphere (b*t)⟫_ℝ = ⟪sphere a, sphere b⟫_ℝ
  calibrated : ∀ h : Invariant Q,
    ⟪sphere 1, motion h (sphere 1)⟫_ℝ = ⟪sphere 1, sphere 4⟫_ℝ ^ 2

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}

def Line.Dimension (L : Line Q) (e : ℝ) : Prop :=
  ∀ b : ℝ, 1 ≤ b → ⟪L.sphere 1, L.sphere b⟫_ℝ = b ^ (-e)

variable (ν) (hS : IsRawField S) (f : RealTest) (hup : ∀ i, 0 < u i) (L : Line Q)

/-- A single true bond tested against magnetic observations. For each
radius, only a family approximating that sphere in the annulus is needed. -/
def Reads : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ F : Test,
    Annular a F ∧ ‖L.sphere a - probe Q F‖ < ε ∧
    Tendsto (fun i => mixed ν hS f (u i) (hup i) a 0 F) atTop
      (𝓝 ⟪L.sphere a, probe Q F⟫_ℝ)

/-- Strong convergence of directions, with no requirement on norms at
different radii. -/
def Directed : Prop :=
  ∀ a : ℝ, 0 < a → Strong hS f hup (fun i => near ν a (u i)) (L.sphere a)

/-- For the two-point problem one may choose either orientation of the
one-dimensional space independently at each radius and at each mesh. -/
def Realizes : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c : ℕ → ℝ, (∀ i, |c i| = 1) ∧
    Strong hS f hup (fun i => c i • near ν a (u i)) (L.sphere a)

variable {ν hS f hup L}

theorem Directed.realizes (h : Directed ν hS f hup L) : Realizes ν hS f hup L := by
  intro a ha
  exact ⟨fun _ => 1, fun _ => abs_one, by simpa only [one_smul] using h a ha⟩

theorem Reads.directed (h : Reads ν hS f hup L) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) : Directed ν hS f hup L := by
  intro a ha ε hε
  obtain ⟨F,hF,he,ht⟩ := h a ha ε hε
  refine ⟨F,he,?_⟩
  have hh : Tendsto (fun i => ‖near ν a (u i) - read ν hS f (reciprocal (u i) (hup i)) F‖ ^ 2)
      atTop (𝓝 (‖L.sphere a - probe Q F‖ ^ 2)) := by
    simp only [norm_sub_sq_real, near_read hν _ le_rfl hF, L.unit ha,
      show ∀ n, ‖near ν a n‖ = 1 from fun n => norm_direction hν _ _]
    exact (tendsto_const_nhds.sub (ht.const_mul 2)).add (tendsto_read_sq ν hS f hc F)
  have hd := hh.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  exact hd.eventually_lt_const he

theorem Reads.realizes (h : Reads ν hS f hup L) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) : Realizes ν hS f hup L :=
  (h.directed hν hc).realizes

/-- A converging direction gives back all weak annular readings. -/
theorem Directed.mixed_limit (h : Directed ν hS f hup L) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {F : Test} (hF : Annular b F) :
    Tendsto (fun i => mixed ν hS f (u i) (hup i) a 0 F) atTop
      (𝓝 ⟪L.sphere a, probe Q F⟫_ℝ) := by
  have ht : Strong hS f hup (fun i => read ν hS f (reciprocal (u i) (hup i)) F)
      (probe Q F) := by
    intro ε hε
    exact ⟨F, by simpa only [sub_self, norm_zero] using hε,
      .of_forall fun _ => by simpa only [sub_self, norm_zero] using hε⟩
  exact ((h a ha).inner hc ht).congr fun i => near_read hν (hup i) hab hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
