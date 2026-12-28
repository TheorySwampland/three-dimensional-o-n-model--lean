module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Isolation

/-! Reduction of the cluster hypothesis to two short-distance
recurrences on the original magnetic columns. The induction uses
the same exponent, outer legs and local arity at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Heat.Dyadic Set Filter

/-- The only analytic input to the enlargement argument. The
elimination polynomials of the two columns need not agree. -/
def Recurrence (P : FieldLaw 2) (Δ κ : ℝ) (N : ℕ) (s α a : ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∀ x : Table N s, (∀ j, ‖x.x j‖ ≤ N+2) → ∀ b ∈ Icc α a,
    ∀ A, Isolated x.x A s b → ∀ i ∈ A, ∀ k > m,
    (∀ j ≤ m, dilation k j ∈ Icc (s ^ (2*b)) (s ^ (3*b))) →
    ∃ (r u : List ℝ) (q U V : ℝ),
      Stable r ∧ Stable u ∧ q ∈ Ico (0:ℝ) 1 ∧ r.length + u.length ≤ m ∧
      price (r ++ u) ≤ K ∧ (price u * U + price r * V)/(1-q) ≤ s ^ (-(11:ℝ)) ∧
      Remainder r (x.column A i k Δ κ (x.marked P)) U q ∧
      Remainder u (x.column A i k Δ κ (x.plain P)) V q

abbrev State (N : ℕ) (s α : ℝ) := {x : Table N s // Reach x α}

variable {N m : ℕ} {s α a Δ κ K : ℝ} {P : FieldLaw 2}

theorem covers (hs : 1 < s) (α : ℝ) :
    localClass P κ N s ⊆ Set.range (fun x : State N s α => x.val.value P κ) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨Table.initial x,initial_reach x hs α⟩, Table.initial_value x P κ⟩

theorem cluster (hα : 0 < α) (hs : 1 < s) (hκ : 0 ≤ κ) (hΔ : Δ ≤ κ)
    (hu : 2 ≤ s ^ α) (hm : 2^(m+1) ≤ s ^ α) (hc : 2 ^ (2*N * (2*N)) ≤ s ^ α)
    (hd : depth N / α ≤ s ^ (5*α)) (hi : Isolates N s α a)
    (hr : Recurrence P Δ κ N s α a m K) :
    Cluster (fun x : State N s α => product x.val.x) (fun x => x.val.value P κ)
      (fun x => Apart x.val.x s a) s α (depth N) (K * ((2:ℝ)^κ)^(2*N)) (s^(-(11:ℝ))) := by
  classical
  refine ⟨fun x => x.val.distance hs, fun x hx => ?_⟩
  obtain ⟨b,hb,A,hA⟩ := hi x.val hx
  obtain ⟨i,hi',_⟩ := hA.pair
  have hb' := hα.trans_le hb.1
  have hle := Real.rpow_le_rpow_of_exponent_le hs.le hb.1
  obtain ⟨k,hk,hp⟩ := dyadic hs hb' (hm.trans hle)
  have ht (j : ℕ) (hj : j ≤ m) :
      dilation k j ∈ Icc (s ^ (2*b)) (s ^ (3*b)) := by
    rw [dilation_prefix (hj.trans hk.le)]
    exact hp j hj
  obtain ⟨r,u,q,U,V,hr',hu',hq,hl,hK,herr,hf,hg⟩ :=
    hr x.val (x.property.bounded hs hα hd) b hb A hA i hi' k hk ht
  let f := x.val.column A i k Δ κ (x.val.marked P)
  let g := x.val.column A i k Δ κ (x.val.plain P)
  have hstep (j : ℕ) (hj : j ≤ r.length + u.length) :
      ∃ y : State N s α, product x.val.x * s ^ α ≤ product y.val.x ∧
        |f j - g j| ≤ ((2:ℝ)^κ)^(2*N) * |y.val.value P κ| := by
    have hspan := ht j (hj.trans hl)
    obtain ⟨hy,hgain⟩ := x.property.next hA hi' hs hb' (hu.trans hle) hspan hb.1 (hc.trans hle)
    exact ⟨⟨_,hy⟩, hgain, Table.prefix_bound hA hi' hs hb' (hu.trans hle) hκ hΔ hspan⟩
  let : Nonempty (State N s α) := ⟨x⟩
  choose! z hz using hstep
  refine ⟨r,u,f,g,q,U,V,((2:ℝ)^κ)^(2*N),k,z,hr',hu',hq,hf,hg,by positivity,
    mul_le_mul_of_nonneg_right hK (by positivity),herr,?_,hz⟩
  exact (congrArg abs (x.val.last A i k P Δ κ)).symm.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
