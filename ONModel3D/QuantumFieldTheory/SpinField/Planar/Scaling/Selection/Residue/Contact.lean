module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Weight

/-! Transfer from actual differentiated equations to the two arc orders.
The limiting analytic reference need only agree with the formal letter
drift through its first nonzero coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

variable {σ ι : Type*} [Fintype ι] {l : Filter σ} {m : ℕ}
variable (X E T : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Power series after restriction to one arc, with letters in X,
columns in E and tables in T. W and D are the two fields evaluated on the table. -/
structure Expansion where
  Y : ℕ → T
  f : ℕ → X
  W : ℕ → E →L[ℝ] T
  D : ℕ → E →L[ℝ] E

/-- The actual secant relates the two drift coordinates. The multipliers
H and L include contraction with t times the velocity of the arc. -/
structure Sample extends Expansion X E T where
  secant : ℕ → X →L[ℝ] E
  H : ℕ → X →L[ℝ] T
  L : ℕ → X →L[ℝ] E

variable {X E T}
variable (P : T →L[ℝ] E) (J : X →L[ℝ] E)

def Expansion.velocity (B : Expansion X E T) : ℕ → E := P ∘ euler B.Y

def Expansion.tableError (B : Expansion X E T) (k : ℕ) : T :=
  euler B.Y k - coeffApply B.W (B.velocity P) k

def Expansion.driftError (B : Expansion X E T) (k : ℕ) : E :=
  J (euler B.f k) - coeffApply B.D (B.velocity P) k

def Sample.change (A : Sample X E T) : ℕ → E := coeffApply A.secant A.f

/-- Finite stationary contact and the differentiated constraints at
actual times. The last table coefficient is only required to be bounded.
There is no convergence assumption on any higher coefficient. -/
structure Contact (l : Filter σ) (m : ℕ) (P : T →L[ℝ] E) (J : X →L[ℝ] E)
    (A : σ → Sample X E T) (B : Expansion X E T) : Prop where
  stationary : ∀ i < m, B.f i = 0
  drift : ∀ i ≤ m, Tendsto (fun s => (A s).f i) l (𝓝 (B.f i))
  table : ∀ i < m, Tendsto (fun s => (A s).Y i) l (𝓝 (B.Y i))
  bounded : IsBoundedUnder (· ≤ ·) l (fun s => ‖(A s).Y m‖)
  response : ∀ i < m, Tendsto (fun s => (A s).W i) l (𝓝 (B.W i))
  feedback : ∀ i < m, Tendsto (fun s => (A s).D i) l (𝓝 (B.D i))
  zero : B.D 0 = 0
  secant : Multiplier l m (fun s => (A s).secant) J
  first : Multiplier l m (fun s => (A s).H) 0
  second : Multiplier l m (fun s => (A s).L) 0
  table_eq : ∀ k < m, Tendsto (fun s =>
    (A s).tableError P k - coeffApply (A s).H (A s).f k) l (𝓝 0)
  drift_eq : ∀ k ≤ m, Tendsto (fun s =>
    euler (A s).change k - coeffApply (A s).D ((A s).velocity P) k -
        coeffApply (A s).L (A s).f k) l (𝓝 0)

variable {P J} {A : σ → Sample X E T} {B : Expansion X E T} {k : ℕ}

theorem Contact.change (h : Contact l m P J A B) (hk : k ≤ m) :
    Tendsto (fun s => (A s).change k) l (𝓝 (J (B.f k))) :=
  h.secant.product h.drift h.stationary hk

private theorem Contact.velocity (h : Contact l m P J A B) (k : ℕ) (hk : k < m) :
    Tendsto (fun s => (A s).velocity P k) l (𝓝 (B.velocity P k)) :=
  (P.continuous.tendsto _).comp ((h.table k hk).const_smul k)

private theorem Contact.velocity_bound (h : Contact l m P J A B) :
    IsBoundedUnder (· ≤ ·) l (fun s => ‖(A s).velocity P m‖) := by
  obtain ⟨C, hc⟩ := h.bounded
  rw [eventually_map] at hc
  refine ⟨‖P‖ * (m * C), eventually_map.mpr ?_⟩
  filter_upwards [hc] with s hs
  apply (P.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

/-- One derivative is lost in reading the table equation. -/
theorem Contact.table_error [l.NeBot] (h : Contact l m P J A B) (hk : k < m) :
    B.tableError P k = 0 := by
  have ht := velocity_product h.response h.velocity h.velocity_bound
    (by intro s; simp [Expansion.velocity]) (by simp [Expansion.velocity])
    (by omega) hk.le (fun he => (hk.ne he).elim)
  have hu := ((h.table k hk).const_smul k).sub ht
  have hv := h.first.product h.drift h.stationary hk.le
  have he := tendsto_nhds_unique (hu.sub hv) (h.table_eq k hk)
  simpa only [Expansion.tableError, euler, zero_apply, sub_zero] using he

/-- The zero value of the feedback recovers one more order in drift. -/
theorem Contact.drift_error [l.NeBot] (h : Contact l m P J A B) (hm : 0 < m)
    (hk : k ≤ m) : B.driftError P J k = 0 := by
  have ht := velocity_product h.feedback h.velocity h.velocity_bound
    (by intro s; simp [Expansion.velocity]) (by simp [Expansion.velocity])
    hm hk (fun _ => h.zero)
  have hu := ((h.change hk).const_smul k).sub ht
  have hv := h.second.product h.drift h.stationary hk
  have he := tendsto_nhds_unique (hu.sub hv) (h.drift_eq k hk)
  simpa only [Expansion.driftError, euler, map_nsmul, zero_apply, sub_zero] using he

/-- Reading on the chart arcs relates the two analytic one-forms to
the limit table and to the analytic replacement. The degree convention
here includes the factor t in front of the derivative. -/
def Reads (l : Filter σ) (P : T →L[ℝ] E) (J : X →L[ℝ] E)
    (α : ι →₀ ℕ) (Y : ι → (ι →₀ ℕ) → T) (g : ι → (ι →₀ ℕ) → E) : Prop :=
  ∀ w hw v, (∀ i, 0 < v i) →
    ∃ A B, Contact l (Finsupp.weight w α) P J A B ∧
      (∀ k < Finsupp.weight w α, arc Y w hw v k = B.tableError P k) ∧
      (∀ k ≤ Finsupp.weight w α, arc g w hw v k = B.driftError P J k)

theorem Reads.orders [l.NeBot] {α : ι →₀ ℕ} {Y : ι → (ι →₀ ℕ) → T}
    {g : ι → (ι →₀ ℕ) → E} (h : Reads l P J α Y g) (hα : α ≠ 0) :
    ArcOrder α 0 Y ∧ ArcOrder α 1 g := by
  constructor
  · intro w hw v hv k hk
    obtain ⟨A, B, hc, he, _⟩ := h w hw v hv
    exact (he k hk).trans (hc.table_error hk)
  intro w hw v hv k hk
  obtain ⟨A, B, hc, _, he⟩ := h w hw v hv
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hα
  rw [Finsupp.zero_apply] at hi
  have hm := (hw i).trans_le (Finsupp.le_weight_of_ne_zero' w hi)
  exact (he k (Nat.le_of_lt_succ hk)).trans (hc.drift_error hm (Nat.le_of_lt_succ hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
